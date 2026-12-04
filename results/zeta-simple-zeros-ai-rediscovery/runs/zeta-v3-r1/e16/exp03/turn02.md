```lean
namespace WeightedOccupation

open Set MeasureTheory

noncomputable section

def J (F : ℝ → ℝ) (q : ℕ) (a b h : ℝ) : ℝ :=
  (∫ x in Icc a b ∩ {t | |F t| ≤ h}, |deriv F x| ^ q) / (2 * h)

theorem integral_abs_pow_symm (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x in (-v)..v, |x| ^ k) = 2 * v ^ (k + 1) / ((k : ℝ) + 1) := by
  have hc : Continuous (fun x : ℝ => ((k : ℝ) + 1) * |x| ^ k) := by fun_prop
  have hn (x : ℝ) (hx : x ∈ uIcc (-v) 0) :
      HasDerivAt (fun y : ℝ => -((-y) ^ (k + 1))) (((k : ℝ) + 1) * |x| ^ k) x := by
    rw [uIcc_of_le (by linarith : -v ≤ 0)] at hx
    have ht : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    simpa [Function.comp_def, Pi.neg_def, abs_of_nonpos hx.2] using
      (((hasDerivAt_pow (k + 1) (-x)).comp x ht).neg)
  have hp (x : ℝ) (hx : x ∈ uIcc 0 v) :
      HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k : ℝ) + 1) * |x| ^ k) x := by
    rw [uIcc_of_le hv] at hx
    simpa [abs_of_nonneg hx.1] using (hasDerivAt_pow (k + 1) x)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hn (hc.intervalIntegrable (-v) 0)
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hc.intervalIntegrable 0 v)
  apply (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr
  calc
    _ = ∫ x in (-v)..v, ((k : ℝ) + 1) * |x| ^ k := by
      rw [intervalIntegral.integral_const_mul, mul_comm]
    _ = (∫ x in (-v)..0, ((k : ℝ) + 1) * |x| ^ k) +
        ∫ x in 0..v, ((k : ℝ) + 1) * |x| ^ k :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-v) 0) (hc.intervalIntegrable 0 v)).symm
    _ = _ := by rw [hi, hj]; simp <;> ring

theorem monomial (m q : ℕ) {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) :
    J (fun x => x ^ (m + 1)) (q + 1) (-1) 1 (v ^ (m + 1)) =
      ((m : ℝ) + 1) ^ (q + 1) * v ^ (q * m) / ((((q + 1) * m : ℕ) : ℝ) + 1) := by
  have hset : Icc (-1 : ℝ) 1 ∩ {x : ℝ | |x ^ (m + 1)| ≤ v ^ (m + 1)} = Icc (-v) v := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      change |x ^ (m + 1)| ≤ v ^ (m + 1) at hx
      rw [abs_pow] at hx
      apply abs_le.mp
      by_contra! h
      have hh : v ^ (m + 1) < |x| ^ (m + 1) := by gcongr
      exact (not_lt_of_ge hx) hh
    · intro hx
      have ha : |x| ≤ v := abs_le.mpr hx
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change |x ^ (m + 1)| ≤ v ^ (m + 1)
      rw [abs_pow]
      gcongr
  have hd (x : ℝ) :
      |deriv (fun t : ℝ => t ^ (m + 1)) x| ^ (q + 1) =
        ((m : ℝ) + 1) ^ (q + 1) * |x| ^ ((q + 1) * m) := by
    rw [(hasDerivAt_pow (m + 1) x).deriv]
    simp [abs_mul, abs_pow, mul_pow, ← pow_mul, Nat.mul_comm,
      abs_of_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)]
  have he : v ^ ((q + 1) * m + 1) = v ^ (m + 1) * v ^ (q * m) := by
    rw [← pow_add]
    congr 1
    ring
  rw [J, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -v ≤ v)]
  simp_rw [hd]
  rw [intervalIntegral.integral_const_mul, integral_abs_pow_symm _ hv.le, he]
  have hden : (((q + 1) * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hv.ne', hden]

theorem branch_mass {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ uIcc a b, DifferentiableAt ℝ F x)
    (hc : ContinuousOn (deriv F) (uIcc a b))
    (hs : (∀ x ∈ uIcc a b, 0 ≤ deriv F x) ∨ (∀ x ∈ uIcc a b, deriv F x ≤ 0)) :
    (∫ x in a..b, |deriv F x|) = |F b - F a| := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (hd x hx).hasDerivAt) hc.intervalIntegrable
  have hn : 0 ≤ ∫ x in a..b, |deriv F x| :=
    intervalIntegral.integral_nonneg hab (fun x _ => abs_nonneg _)
  rcases hs with hs | hs
  · have he : (∫ x in a..b, |deriv F x|) = ∫ x in a..b, deriv F x :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonneg (hs x hx)
    rw [he, hf] at hn ⊢
    exact (abs_of_nonneg hn).symm
  · have he : (∫ x in a..b, |deriv F x|) = ∫ x in a..b, -(deriv F x) :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonpos (hs x hx)
    rw [he, intervalIntegral.integral_neg, hf] at hn ⊢
    exact (abs_of_nonpos (by linarith : F b - F a ≤ 0)).symm

theorem branch_error (q : ℕ) {F : ℝ → ℝ} {a b w δ : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ uIcc a b, DifferentiableAt ℝ F x)
    (hc : ContinuousOn (deriv F) (uIcc a b))
    (hs : (∀ x ∈ uIcc a b, 0 ≤ deriv F x) ∨ (∀ x ∈ uIcc a b, deriv F x ≤ 0))
    (hw : ∀ x ∈ Icc a b, |(|deriv F x| ^ q) - w| ≤ δ) :
    |(∫ x in a..b, |deriv F x| ^ (q + 1)) - w * |F b - F a|| ≤ δ * |F b - F a| := by
  have hm := branch_mass hab hd hc hs
  have ha : ContinuousOn (fun x => |deriv F x|) (uIcc a b) := hc.abs
  have hl : (∫ x in a..b, (w - δ) * |deriv F x|) ≤
      ∫ x in a..b, |deriv F x| ^ (q + 1) := by
    apply intervalIntegral.integral_mono_on hab (continuousOn_const.mul ha).intervalIntegrable
      (ha.pow _).intervalIntegrable
    intro x hx
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hw x hx)).1]) (abs_nonneg _)
  have hu : (∫ x in a..b, |deriv F x| ^ (q + 1)) ≤
      ∫ x in a..b, (w + δ) * |deriv F x| := by
    apply intervalIntegral.integral_mono_on hab (ha.pow _).intervalIntegrable
      (continuousOn_const.mul ha).intervalIntegrable
    intro x hx
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hw x hx)).2]) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul, hm] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end WeightedOccupation
```
