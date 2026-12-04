```lean
namespace WeilDenominator

open MeasureTheory Set

private theorem cos_quadratic_minorant (v : ℝ) : 1 - v^2/2 ≤ Real.cos v := by
  have hs : |Real.sin (v/2)| ≤ |v/2| := by
    first
    | exact Real.abs_sin_le_abs _
    | have H (a : ℝ) (ha : 0 < a) : |Real.sin a| ≤ a := by
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ha
          Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
        simp only [Real.sin_zero, sub_zero] at hc
        rw [← (eq_div_iff ha.ne').mp hc, abs_mul, abs_of_pos ha]
        exact mul_le_of_le_one_left ha.le
          (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
      rcases lt_trichotomy (v/2) 0 with h | h | h
      · simpa [abs_of_neg h] using H (-(v/2)) (neg_pos.mpr h)
      · simp [h]
      · simpa [abs_of_pos h] using H (v/2) h
  have hsq := mul_self_le_mul_self (abs_nonneg _) hs
  have hd := Real.cos_two_mul (v/2)
  rw [show 2*(v/2) = v by ring] at hd
  nlinarith only [hsq, sq_abs (Real.sin (v/2)), sq_abs (v/2), hd,
    Real.sin_sq_add_cos_sq (v/2)]

theorem box_quadratic_bound {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    1/3 - x^2/60 ≤
      ∫ u in (0:ℝ)..1, (1-u)^2 * Real.cosh (y*u) * Real.cos (x*u) := by
  let P := fun u : ℝ => u - u^2 + u^3/3 - x^2 * (u^3/6 - u^4/4 + u^5/10)
  have hd (u : ℝ) : HasDerivAt P ((1-u)^2 * (1-(x*u)^2/2)) u := by
    have h₃ := hasDerivAt_pow 3 u
    have h₄ := hasDerivAt_pow 4 u
    have h₅ := hasDerivAt_pow 5 u
    convert ((((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).add (h₃.div_const 3)).sub
      ((((h₃.div_const 6).sub (h₄.div_const 4)).add (h₅.div_const 10)).const_mul (x^2)))
      using 1 <;> first | rfl | (dsimp [P]; ring)
  have hf : Continuous (fun u : ℝ => (1-u)^2 * (1-(x*u)^2/2)) := by fun_prop
  have hg : Continuous (fun u : ℝ => (1-u)^2 * Real.cosh (y*u) * Real.cos (x*u)) := by
    fun_prop
  calc
    1/3 - x^2/60 = P 1 - P 0 := by dsimp [P]; ring
    _ = ∫ u in (0:ℝ)..1, (1-u)^2 * (1-(x*u)^2/2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hf.intervalIntegrable _ _)).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      intro u hu
      have hxu : |x*u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left hu.1 hx).trans hu.2
      have hsq := mul_self_le_mul_self (abs_nonneg _) hxu
      have hlow := cos_quadratic_minorant (x*u)
      have hpos : 0 ≤ Real.cos (x*u) := by nlinarith only [hlow, hsq, sq_abs (x*u)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hlow.trans (le_mul_of_one_le_left hpos (Real.one_le_cosh _))) (sq_nonneg _)

theorem central_box_lower {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    (19/60 : ℝ) ≤ ∫ u in (0:ℝ)..1, (1-u)^2 * Real.cosh (y*u) * Real.cos (x*u) := by
  apply le_trans _ (box_quadratic_bound hx y)
  nlinarith only [mul_self_le_mul_self (abs_nonneg _) hx, sq_abs x]

end WeilDenominator
```
