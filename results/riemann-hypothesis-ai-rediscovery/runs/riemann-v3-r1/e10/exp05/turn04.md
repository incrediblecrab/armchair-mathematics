```lean
open MeasureTheory Set
open scoped BigOperators

theorem pick_band_minorant_of_zeta_bound {t : ℝ} (ht : 14 ≤ |t|)
    (hζ : ‖riemannZeta (⟨1 / 2, t⟩ : ℂ)‖ < 5) :
    ‖pickZetaB (⟨1 / 2, t⟩ : ℂ)‖ < 1 / 8 := by
  let s : ℂ := ⟨1 / 2, t⟩
  have hre : s.re = 1 / 2 := rfl
  have h1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    norm_num at hre
  have hn : 14 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have he : ‖s - 1‖ = ‖s‖ := by
    have hh : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero, hre]
      ring
    nlinarith only [hh, norm_nonneg (s - 1), norm_nonneg s]
  change ‖riemannZeta s‖ < 5 at hζ
  change ‖pickZetaB s‖ < 1 / 8
  rw [pickZetaB, if_neg h1, norm_div, norm_mul, norm_mul, norm_pow, he,
    show ‖(4 : ℂ)‖ = 4 by norm_num, div_lt_iff₀ (by positivity : 0 < 4 * ‖s‖ ^ 2)]
  nlinarith only [mul_pos (by linarith only [hn] : 0 < ‖s‖)
    (by linarith only [hn, hζ] : 0 < ‖s‖ / 2 - ‖riemannZeta s‖)]

theorem pick_positive_measure_form {ι : Type*} [Fintype ι]
    (x H v : ι → ℝ) (hx : ∀ i, 0 < x i)
    (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ i, Integrable (fun t : ℝ => x i / (x i ^ 2 + t ^ 2)) μ)
    (hH : ∀ i, H i = a * x i + ∫ t : ℝ, x i / (x i ^ 2 + t ^ 2) ∂μ) :
    0 ≤ ∑ i, ∑ j, v i * v j * ((H i + H j) / (x i + x j)) := by
  classical
  let q (i : ι) (t : ℝ) := x i / (x i ^ 2 + t ^ 2)
  let W (i j : ι) := v i * v j / (x i + x j)
  let K (i j : ι) (t : ℝ) := W i j * (q i t + q j t)
  have hK (i j : ι) : Integrable (K i j) μ :=
    ((hi i).add (hi j)).const_mul _
  have split_entry (i j : ι) :
      v i * v j * ((H i + H j) / (x i + x j)) =
        a * (v i * v j) + ∫ t, K i j t ∂μ := by
    dsimp only [K, W, q]
    rw [integral_const_mul, integral_add (hi i) (hi j), hH i, hH j]
    field_simp [(add_pos (hx i) (hx j)).ne'] <;> ring
  have pos_kernel (t : ℝ) : 0 ≤ ∑ i, ∑ j, K i j t := by
    let f (i : ι) := v i * x i / (x i ^ 2 + t ^ 2)
    let g (i : ι) := v i * t / (x i ^ 2 + t ^ 2)
    have hd (i : ι) : x i ^ 2 + t ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hx i)) (sq_nonneg t)).ne'
    have h (i j : ι) : K i j t = f i * f j + g i * g j := by
      dsimp only [K, W, q, f, g]
      field_simp [hd, (add_pos (hx i) (hx j)).ne'] <;> ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have exch (F : ι → ℝ → ℝ) (hF : ∀ i, Integrable (F i) μ) (S : Finset ι) :
      Integrable (fun t => ∑ i ∈ S, F i t) μ ∧
        (∫ t, ∑ i ∈ S, F i t ∂μ) = ∑ i ∈ S, ∫ t, F i t ∂μ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hn ih =>
      simp only [Finset.sum_insert hn]
      exact ⟨(hF i).add ih.1, (integral_add (hF i) ih.1).trans
        (congrArg (fun b : ℝ => (∫ t, F i t ∂μ) + b) ih.2)⟩
  have row (i : ι) := exch (K i) (hK i) Finset.univ
  have allRows := exch (fun i t => ∑ j, K i j t) (fun i => (row i).1) Finset.univ
  calc
    0 ≤ a * ((∑ i, v i) * (∑ i, v i)) + ∫ t, ∑ i, ∑ j, K i j t ∂μ :=
      add_nonneg (mul_nonneg ha (mul_self_nonneg _)) (integral_nonneg pos_kernel)
    _ = ∑ i, ∑ j, v i * v j * ((H i + H j) / (x i + x j)) := by
      rw [allRows.2]
      simp only [(row _).2, split_entry, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]

theorem pick_poisson_interval {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (∫ t in a..b, x / (x^2 + t^2)) = Real.arctan (b/x) - Real.arctan (a/x) := by
  have hd (t : ℝ) : 0 < x^2 + t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg t)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have h := (Real.hasDerivAt_arctan (t / x)).comp t ((hasDerivAt_id t).div_const x)
    have he : 1 / (1 + (t / x)^2) * (1 / x) = x / (x^2 + t^2) := by
      field_simp [hx.ne', (hd t).ne', (show 0 < 1 + (t / x)^2 by positivity).ne'] <;> ring
    rwa [← he]
  · exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (hd t).ne')).intervalIntegrable a b
```
