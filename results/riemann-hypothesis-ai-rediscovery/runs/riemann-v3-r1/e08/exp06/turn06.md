```lean
open MeasureTheory Set Filter
open scoped Interval Topology

theorem poissonNewton_cpow_deriv {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)^w) (w * (x : ℂ)^(w - 1)) x := by
  have h : HasDerivAt (fun t : ℂ => t^w) (w * (x : ℂ)^(w - 1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (x : ℂ)).cpow_const (c := w)
        (Or.inl hx : (x : ℂ) ∈ Complex.slitPlane))
  exact h.comp_ofReal

theorem poissonNewton_mellin_interval (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x : ℂ)^(-z) * Complex.exp (-(x : ℂ))) -
      z * (∫ x in a..b, (x : ℂ)^(-z - 1) * (1 - Complex.exp (-(x : ℂ)))) =
      (b : ℂ)^(-z) * (1 - Complex.exp (-(b : ℂ))) -
      (a : ℂ)^(-z) * (1 - Complex.exp (-(a : ℂ))) := by
  let E := fun x : ℝ => Complex.exp (-(x : ℂ))
  let G := fun x : ℝ => (x : ℂ)^(-z) * (1 - E x)
  let g := fun x : ℝ => (x : ℂ)^(-z) * E x
  let h := fun x : ℝ => (x : ℂ)^(-z - 1) * (1 - E x)
  have he (x : ℝ) : HasDerivAt E (-E x) x := by
    have hc : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (-E x) (x : ℂ) := by
      simpa [E] using ((Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ)
        (hasDerivAt_id (x : ℂ)).neg)
    exact hc.comp_ofReal
  have xpos {x : ℝ} (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hgi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((poissonNewton_cpow_deriv (xpos hx) (-z)).continuousAt.mul
      (he x).continuousAt).continuousWithinAt
  have hzc : IntervalIntegrable (fun x => z * h x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (continuousAt_const.mul ((poissonNewton_cpow_deriv (xpos hx) (-z - 1)).continuousAt.mul
      (continuousAt_const.sub (he x).continuousAt))).continuousWithinAt
  change (∫ x in a..b, g x) - z * (∫ x in a..b, h x) = G b - G a
  calc
    _ = ∫ x in a..b, g x - z * h x := by
      rw [intervalIntegral.integral_sub hgi hzc, intervalIntegral.integral_const_mul]
    _ = _ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hgi.sub hzc)
      intro x hx
      convert (poissonNewton_cpow_deriv (xpos hx) (-z)).mul ((he x).const_sub (1 : ℂ))
        using 1 <;> dsimp only [g, h, G] <;> ring

#guard_msgs (drop error, pass info) in
#check integral_Ioi_of_hasDerivAt_of_tendsto
#guard_msgs (drop error, pass info) in
#check integral_Ioi_of_hasDerivAt_of_tendsto'
#guard_msgs (drop error, pass info) in
#check intervalIntegral_tendsto_integral_Ioi
#guard_msgs (drop error, pass info) in
#check intervalIntegral_tendsto_integral_Ioi_of_nonneg
#guard_msgs (drop error, pass info) in
#check Complex.GammaIntegral_convergent
#guard_msgs (drop error, pass info) in
#check Complex.GammaIntegral_eq_integral
#guard_msgs (drop error, pass info) in
#check integrableOn_Ioo_rpow_iff
#guard_msgs (drop error, pass info) in
#check integrableOn_Ioi_rpow_iff
#guard_msgs (drop error, pass info) in
#check Real.tendsto_rpow_neg_atTop
#guard_msgs (drop error, pass info) in
#check Real.tendsto_rpow_neg_atTop_of_pos
#guard_msgs (drop error, pass info) in
#check Real.continuousAt_rpow_const
#guard_msgs (drop error, pass info) in
#check mellin_hasDerivAt
#guard_msgs (drop error, pass info) in
#check mellin_congr
```
