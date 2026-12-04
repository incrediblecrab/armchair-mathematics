```lean
namespace WeilDenominator

open MeasureTheory Set

noncomputable section

def weight (y u : ℝ) : ℝ := (1-u)^2 * Real.cosh (y*u)

def kernelRe (x y : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, weight y u * Real.cos (x*u)

def weight₁ (y u : ℝ) : ℝ :=
  (-2)*(1-u)*Real.cosh (y*u) + (1-u)^2*(y*Real.sinh (y*u))

def weight₂ (y u : ℝ) : ℝ :=
  2*Real.cosh (y*u) - 4*(1-u)*y*Real.sinh (y*u) +
    ((1-u)*y)^2*Real.cosh (y*u)

theorem weight_derivs (y u : ℝ) :
    HasDerivAt (weight y) (weight₁ y u) u ∧
    HasDerivAt (weight₁ y) (weight₂ y u) u := by
  have ht : HasDerivAt (fun v : ℝ => 1-v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have hl : HasDerivAt (fun v : ℝ => y*v) y u := by
    simpa using (hasDerivAt_id u).const_mul y
  have hc := (Real.hasDerivAt_cosh (y*u)).comp u hl
  have hs := (Real.hasDerivAt_sinh (y*u)).comp u hl
  constructor
  · convert (ht.pow 2).mul hc using 1 <;> first | rfl | (dsimp [weight, weight₁]; ring)
  · convert (((ht.const_mul (-2)).mul hc).add ((ht.pow 2).mul (hs.const_mul y))) using 1 <;>
      first | rfl | (dsimp [weight₁, weight₂]; ring)

theorem weight₂_nonneg {y u : ℝ} (hy : |y| ≤ 1/2) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ weight₂ y u := by
  have hs : |Real.sinh (y*u)| ≤ Real.cosh (y*u) := by
    apply abs_le.mpr
    rw [Real.sinh_eq, Real.cosh_eq]
    constructor <;> linarith [Real.exp_pos (y*u), Real.exp_pos (-(y*u))]
  have hc := (Real.cosh_pos (y*u)).le
  have hys : y * Real.sinh (y*u) ≤ (1/2:ℝ) * Real.cosh (y*u) := calc
    _ ≤ |y * Real.sinh (y*u)| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul hy hs (abs_nonneg _) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hys (sub_nonneg.mpr hu.2)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-u ≤ 1 by linarith [hu.1])
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hc)
  unfold weight₂
  nlinarith only [h₁, h₂, mul_nonneg (sq_nonneg ((1-u)*y)) hc]

theorem kernel_identity (x y : ℝ) :
    x^2 * kernelRe x y = ∫ u in (0:ℝ)..1, weight₂ y u * (1-Real.cos (x*u)) := by
  have hd (u : ℝ) : HasDerivAt
      (fun v => weight₁ y v * (1-Real.cos (x*v)) - x * weight y v * Real.sin (x*v))
      (weight₂ y u * (1-Real.cos (x*u)) - x^2 * (weight y u * Real.cos (x*u))) u := by
    obtain ⟨hw, hw₁⟩ := weight_derivs y u
    have hl : HasDerivAt (fun v : ℝ => x*v) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hc := (Real.hasDerivAt_cos (x*u)).comp u hl
    have hs := (Real.hasDerivAt_sin (x*u)).comp u hl
    convert (hw₁.mul (hc.const_sub 1)).sub ((hw.const_mul x).mul hs) using 1 <;>
      first | rfl | (dsimp; ring)
  have hA : Continuous (fun u => weight₂ y u * (1-Real.cos (x*u))) := by
    unfold weight₂
    fun_prop
  have hB : Continuous (fun u => x^2 * (weight y u * Real.cos (x*u))) := by
    unfold weight
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) ((hA.sub hB).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at he
  have hz : (∫ u in (0:ℝ)..1, weight₂ y u * (1-Real.cos (x*u))) -
      x^2 * kernelRe x y = 0 := by
    simpa [kernelRe, weight₁, weight] using he
  linarith

theorem kernel_strip_nonneg (x : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    0 ≤ kernelRe x y := by
  by_cases hx : x = 0
  · subst x
    apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1)
    intro u _
    simp only [weight, zero_mul, Real.cos_zero, mul_one]
    exact mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
  · have hp : 0 ≤ x^2 * kernelRe x y := by
      rw [kernel_identity]
      apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1)
      intro u hu
      exact mul_nonneg (weight₂_nonneg hy hu) (sub_nonneg.mpr (Real.cos_le_one _))
    by_contra! hn
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) hn)

end
end WeilDenominator
```
