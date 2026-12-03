```lean
set_option maxHeartbeats 2000000 in
open MeasureTheory intervalIntegral in
/-- Numerical margin for the linear-Q mollifier. This does not assert the
analytic estimate relating the integral to the count of simple zeros. -/
theorem linear_Q_mollifier_margin :
    let R : ℝ := 6 / 5
    let θ : ℝ := 571 / 1000
    let P := fun u : ℝ => (5*u + u^3) / 6
    let Q := fun v : ℝ => 1 - 41/40*v
    1 + (1 / θ) * (∫ v in (0 : ℝ)..1, Real.exp (2*R*v) *
        (∫ u in (0 : ℝ)..1, ((5 + 3*u^2)/6 * Q v +
          P u * (θ * (R * Q v - 41/40)))^2)) <
      Real.exp (R * (1 - 77/192)) := by
  dsimp only
  have inner (q d : ℝ) :
      (∫ u in (0 : ℝ)..1, ((5 + 3*u^2)/6 * q + (5*u + u^3)/6 * d)^2) =
        46/45*q^2 + q*d + 55/189*d^2 := by
    calc
      _ = ∫ u in (0 : ℝ)..1,
          25*q^2/36 + (50*q*d/36)*u^1 + ((30*q^2 + 25*d^2)/36)*u^2 +
          (40*q*d/36)*u^3 + ((9*q^2 + 10*d^2)/36)*u^4 +
          (6*q*d/36)*u^5 + (d^2/36)*u^6 := by
            apply intervalIntegral.integral_congr
            intro u _
            ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable <;> fun_prop)) only
          [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const, integral_pow]
        <;> norm_num [smul_eq_mul] <;> ring
  have outer (A B C : ℝ) :
      (∫ v in (0 : ℝ)..1, Real.exp (12/5*v) *
        ((12/5*A)*v^2 + (12/5*B + 2*A)*v + (12/5*C + B))) =
        Real.exp (12/5) * (A+B+C) - C := by
    let F := fun v : ℝ => Real.exp (12/5*v) * ((A*v+B)*v+C)
    have hd (v : ℝ) : HasDerivAt F (Real.exp (12/5*v) *
        ((12/5*A)*v^2 + (12/5*B + 2*A)*v + (12/5*C + B))) v := by
      have h₁ := ((hasDerivAt_id v).const_mul (12/5 : ℝ)).exp
      have h₂ := ((((hasDerivAt_id v).const_mul A).add_const B).mul
        (hasDerivAt_id v)).add_const C
      convert h₁.mul h₂ using 1 <;> first
        | rfl
        | (funext x <;> dsimp [F, id, Pi.mul_apply] <;> ring)
        | (dsimp [F, id] <;> ring)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun v _ => hd v)
      (by apply Continuous.intervalIntegrable; fun_prop)
    simpa [F] using hi
  simp_rw [inner]
  let q := fun v : ℝ => 1 - 41/40*v
  let d := fun v : ℝ => (571/1000) * (6/5*q v - 41/40)
  let f := fun v : ℝ => 46/45*(q v)^2 + q v*d v + 55/189*(d v)^2
  change 1 + (1 / ((571 : ℝ)/1000)) *
      (∫ v in (0 : ℝ)..1, Real.exp (2*(6/5)*v) * f v) <
    Real.exp (6/5 * (1 - 77/192))
  let a := (f 1 + f (-1))/2 - f 0
  let b := (f 1 - f (-1))/2
  let A := a / (12/5)
  let B := (b - 2*A) / (12/5)
  let C := (f 0 - B) / (12/5)
  have hval : (∫ v in (0 : ℝ)..1, Real.exp (2*(6/5)*v) * f v) =
      Real.exp (12/5) * (A+B+C) - C := by
    rw [← outer A B C, show (2*(6/5) : ℝ) = 12/5 by norm_num]
    apply intervalIntegral.integral_congr
    intro v _
    apply congrArg (fun z : ℝ => Real.exp (12/5*v) * z)
    dsimp [C, B, A, a, b, f, d, q]
    ring
  rw [hval]
  have hupper : Real.exp (12/5) < 110232/10000 := by
    by_contra! hn
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 110232/10000) hn 5
    have he : Real.exp (12/5) ^ 5 = Real.exp 1 ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [he] at h
    have he₁ : Real.exp 1 ≤ 2718282/1000000 := by linarith [Real.exp_one_lt_d9]
    have hh := h.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he₁ 12)
    norm_num at hh
  calc
    1 + (1 / ((571 : ℝ)/1000)) * (Real.exp (12/5) * (A+B+C) - C) <
        (20517/10000 : ℝ) := by
      norm_num [C, B, A, a, b, f, d, q] <;> linarith only [hupper]
    _ < Real.exp (6/5 * (1 - 77/192)) := by
      rw [show (6/5 * (1 - 77/192) : ℝ) = 23/32 by norm_num]
      by_contra! hn
      have he₁ : (27182/10000 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27182/10000) he₁ 23
      have he : Real.exp 1 ^ 23 = Real.exp (23/32) ^ 32 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [he] at h
      have hh := h.trans (pow_le_pow_left₀ (Real.exp_pos _).le hn 32)
      norm_num at hh
```
