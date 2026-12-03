```lean
namespace CircleCascade

-- Here u is the radial speed, G is the absolute angular momentum, and
-- F is the outward spatial derivative of pressure on the material circle.
theorem pressure_work_derivative
    {r u F : ℝ → ℝ} {G t : ℝ} (hr : 0 < r t)
    (hu : HasDerivAt r (u t) t)
    (ha : HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t) :
    HasDerivAt (fun s => -(r s * u s) - 2 * G * Real.log (r s))
      (r t * F t - (u t + G / r t) ^ 2) t := by
  convert (hu.mul ha).neg.sub ((hu.log hr.ne').const_mul (2 * G)) using 1 <;>
    dsimp <;> field_simp [hr.ne'] <;> ring

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_nonneg
#check ContinuousOn.intervalIntegrable
#check Set.uIcc_of_le
#check Real.log_div

end CircleCascade
```
