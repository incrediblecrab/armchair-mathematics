import Mathlib

/-!
# The smoothed absolute value and the scalar comparisons (layer L2)

`smooth t z = |z| + (t − |z|)₊² / (2t)` is `|z|` smoothed on `|z| < t`. It is the maximum over
`|v| ≤ 1` of the affine functions `v z + t (1 − v²)/2`, hence jointly convex in `(t, z)` and
nondecreasing in `t`, and it dominates `√(z² + w) − w/(2t)`.
-/

namespace QuantumRAC

/-- `f_t(z) = |z| + (t − |z|)₊² / (2t)`; `f_0(z) = |z|`. -/
noncomputable def smooth (t z : ℝ) : ℝ := |z| + (max (t - |z|) 0) ^ 2 / (2 * t)

lemma smooth_zero (z : ℝ) : smooth 0 z = |z| := by
  simp [smooth]

lemma smooth_neg (t z : ℝ) : smooth t (-z) = smooth t z := by
  simp [smooth]

lemma abs_le_smooth {t : ℝ} (ht : 0 ≤ t) (z : ℝ) : |z| ≤ smooth t z := by
  unfold smooth
  apply le_add_of_nonneg_right
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ht)

private lemma smooth_eq_outer {t z : ℝ} (hz : t ≤ |z|) : smooth t z = |z| := by
  simp [smooth, max_eq_right (sub_nonpos.mpr hz)]

private lemma smooth_eq_inner {t z : ℝ} (ht : 0 < t) (hz : |z| ≤ t) :
    smooth t z = (t ^ 2 + z ^ 2) / (2 * t) := by
  have halg (a : ℝ) :
      a + (t - a) ^ 2 / (2 * t) = (t ^ 2 + a ^ 2) / (2 * t) := by
    field_simp [ne_of_gt ht] <;> ring
  rw [smooth, max_eq_left (sub_nonneg.mpr hz), halg, sq_abs]

private lemma smooth_coeff_nonneg {v : ℝ} (hv : |v| ≤ 1) : 0 ≤ 1 - v ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hv
  nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]

/-- Every affine minorant `v z + t (1 − v²)/2` with `|v| ≤ 1`. -/
lemma affine_le_smooth {t : ℝ} (ht : 0 ≤ t) {v : ℝ} (hv : |v| ≤ 1) (z : ℝ) :
    v * z + t * (1 - v ^ 2) / 2 ≤ smooth t z := by
  rcases le_or_gt t (|z|) with hz | hz
  · rw [smooth_eq_outer hz]
    have hvz : v * z ≤ |v| * |z| := by
      simpa only [abs_mul] using (le_abs_self (v * z))
    calc
      v * z + t * (1 - v ^ 2) / 2 ≤
          |v| * |z| + |z| * (1 - v ^ 2) / 2 := by
        linarith only [hvz, mul_le_mul_of_nonneg_right hz (smooth_coeff_nonneg hv)]
      _ ≤ |z| := by
        rw [← sq_abs v]
        nlinarith only [mul_nonneg (abs_nonneg z) (sq_nonneg (1 - |v|))]
  · have hpos : 0 < t := lt_of_le_of_lt (abs_nonneg z) hz
    rw [smooth_eq_inner hpos hz.le]
    apply (le_div_iff₀ (show 0 < 2 * t by positivity)).2
    nlinarith only [sq_nonneg (z - t * v)]

/-- The maximum is attained. -/
lemma exists_affine_eq_smooth {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ∃ v : ℝ, |v| ≤ 1 ∧ smooth t z = v * z + t * (1 - v ^ 2) / 2 := by
  rcases le_or_gt t (|z|) with hz | hz
  · rw [smooth_eq_outer hz]
    by_cases h : 0 ≤ z
    · refine ⟨1, by norm_num, ?_⟩
      simp [abs_of_nonneg h]
    · refine ⟨-1, by norm_num, ?_⟩
      rw [abs_of_neg (lt_of_not_ge h)] <;> ring
  · have hpos : 0 < t := lt_of_le_of_lt (abs_nonneg z) hz
    refine ⟨z / t, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hpos]
      exact (div_le_iff₀ hpos).2 (by simpa only [one_mul] using hz.le)
    · rw [smooth_eq_inner hpos hz.le]
      field_simp [ne_of_gt hpos] <;> ring

lemma smooth_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (z : ℝ) : smooth t z ≤ smooth t' z := by
  obtain ⟨v, hv, he⟩ := exists_affine_eq_smooth ht z
  calc
    smooth t z = v * z + t * (1 - v ^ 2) / 2 := he
    _ ≤ v * z + t' * (1 - v ^ 2) / 2 := by
      linarith only [mul_le_mul_of_nonneg_right htt (smooth_coeff_nonneg hv)]
    _ ≤ smooth t' z := affine_le_smooth (ht.trans htt) hv z

/-- Joint convexity in `(t, z)` on `t ≥ 0`. -/
lemma smooth_convex {t t' z z' θ : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    smooth (θ * t + (1 - θ) * t') (θ * z + (1 - θ) * z') ≤
      θ * smooth t z + (1 - θ) * smooth t' z' := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hmix : 0 ≤ θ * t + (1 - θ) * t' :=
    add_nonneg (mul_nonneg hθ ht) (mul_nonneg hθ' ht')
  obtain ⟨v, hv, he⟩ := exists_affine_eq_smooth hmix (θ * z + (1 - θ) * z')
  rw [he]
  calc
    v * (θ * z + (1 - θ) * z') + (θ * t + (1 - θ) * t') * (1 - v ^ 2) / 2 =
        θ * (v * z + t * (1 - v ^ 2) / 2) +
          (1 - θ) * (v * z' + t' * (1 - v ^ 2) / 2) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (affine_le_smooth ht hv z) hθ)
      (mul_le_mul_of_nonneg_left (affine_le_smooth ht' hv z') hθ')

/-- The tangent bound: `√(z² + w) ≤ f_t(z) + w/(2t)`. -/
lemma sqrt_le_smooth {t : ℝ} (ht : 0 < t) {w : ℝ} (hw : 0 ≤ w) (z : ℝ) :
    Real.sqrt (z ^ 2 + w) ≤ smooth t z + w / (2 * t) := by
  let r := Real.sqrt (z ^ 2 + w)
  have hr2 : r ^ 2 = z ^ 2 + w := Real.sq_sqrt (add_nonneg (sq_nonneg z) hw)
  have hd : 0 < 2 * t := by positivity
  change r ≤ smooth t z + w / (2 * t)
  rcases le_or_gt t (|z|) with hz | hz
  · rw [smooth_eq_outer hz]
    have har : |z| ≤ r := by
      simpa only [r, Real.sqrt_sq_eq_abs] using
        (Real.sqrt_le_sqrt (show z ^ 2 ≤ z ^ 2 + w from le_add_of_nonneg_right hw))
    have hdiff : r - |z| ≤ w / (2 * t) := by
      apply (le_div_iff₀ hd).2
      nlinarith only [hr2, sq_abs z, sq_nonneg (r - |z|),
        mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr har)]
    linarith only [hdiff]
  · rw [smooth_eq_inner ht hz.le, ← add_div]
    apply (le_div_iff₀ hd).2
    nlinarith only [hr2, sq_nonneg (r - t)]

/-- Chord below the concave square root: if `c ≥ (β + √n)/(2β²)` and `0 ≤ u ≤ n/β² − 1`,
then `β + u/(2c) ≤ β √(1 + u)`. -/
lemma linear_le_beta_sqrt {β n c u : ℝ} (hβ : 0 < β) (hβn : β ^ 2 ≤ n)
    (hc : (β + Real.sqrt n) / (2 * β ^ 2) ≤ c) (hu : 0 ≤ u) (hu₀ : u ≤ n / β ^ 2 - 1) :
    β + u / (2 * c) ≤ β * Real.sqrt (1 + u) := by
  let r := Real.sqrt (1 + u)
  have hnon : 0 ≤ 1 + u := by linarith only [hu]
  have hr : 1 ≤ r := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hu)
  have hr2 : r ^ 2 = 1 + u := Real.sq_sqrt hnon
  have hb2 : 0 < β ^ 2 := by positivity
  have hd : 0 < 2 * β ^ 2 := by positivity
  have hc' : β + Real.sqrt n ≤ c * (2 * β ^ 2) := (div_le_iff₀ hd).1 hc
  have hcpos : 0 < c :=
    lt_of_lt_of_le (div_pos (add_pos_of_pos_of_nonneg hβ (Real.sqrt_nonneg n)) hd) hc
  have hu' : 1 + u ≤ n / β ^ 2 := by linarith only [hu₀]
  have hbr : r * β ≤ Real.sqrt n := by
    simpa only [r, Real.sqrt_mul hnon, Real.sqrt_sq hβ.le] using
      (Real.sqrt_le_sqrt ((le_div_iff₀ hb2).1 hu'))
  have hcoef : r + 1 ≤ 2 * c * β := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right h hβ, hbr, hc']
  have hdiv : u / (2 * c) ≤ β * r - β := by
    apply (div_le_iff₀ (show 0 < 2 * c by positivity)).2
    nlinarith only [hr2, mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hr)]
  change β + u / (2 * c) ≤ β * r
  linarith only [hdiv]


end QuantumRAC
