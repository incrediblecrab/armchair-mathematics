```lean
-- Q = ∫ q |S|², G = ‖∇|S|‖₂², and W is the force pairing.
private theorem strain_rate_of_form_bound
    {dY Y Z Q G W F Λ : ℝ}
    (hZ : 0 ≤ Z)
    (hbalance : dY / 2 + Z = 2 * Q + W)
    (hwork : W ≤ F * Real.sqrt Z)
    (hgrad : G ≤ Z / 2)
    (hform : Q - G / 2 ≤ Λ * (Y / 2)) :
    dY ≤ 2 * Λ * Y + F ^ 2 := by
  nlinarith [sq_nonneg (F - Real.sqrt Z), Real.sq_sqrt hZ]

private theorem strain_log_deriv_bound
    {Y : ℝ → ℝ} {t D L B : ℝ}
    (hd : HasDerivAt Y D t) (hY : 0 ≤ Y t)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hrate : D ≤ 2 * L * Y t + B) :
    HasDerivAt (fun r => Real.log (1 + Y r)) (D / (1 + Y t)) t ∧
      D / (1 + Y t) ≤ 2 * L + B := by
  have hp : 0 < 1 + Y t := by linarith
  have h1 : HasDerivAt (fun r => 1 + Y r) D t := by
    simpa using hd.const_add (1 : ℝ)
  refine ⟨?_, (div_le_iff₀ hp).2 ?_⟩
  · simpa [div_eq_mul_inv, mul_comm] using h1.log hp.ne'
  · nlinarith [mul_nonneg hB hY]

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_mono_on
#check monotoneOn_of_deriv_nonneg
#check HasDerivAt.inv
#check Real.log_le_log_iff
```
