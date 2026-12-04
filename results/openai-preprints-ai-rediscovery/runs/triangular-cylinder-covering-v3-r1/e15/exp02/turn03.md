```lean
private theorem needle_root_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.sqrt (k^2+z^2))
      (x / Real.sqrt (k^2+x^2)) x := by
  have hp : 0 < k^2+x^2 := by positivity
  convert (((hasDerivAt_const x (k^2)).add ((hasDerivAt_id x).pow 2)).sqrt hp.ne') using 1 <;>
    dsimp <;> ring

theorem needle_kernel_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z / Real.sqrt (k^2+z^2))
      (k^2 / (Real.sqrt (k^2+x^2))^3) x := by
  let R := Real.sqrt (k^2+x^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
  convert (hasDerivAt_id x).div (needle_root_deriv hk x) hR.ne' using 1
  · funext z; rfl
  · change k^2/R^3 = (1*R-x*(x/R))/R^2
    rw [show k^2 = R^2-x^2 by linarith only [hR2]]
    field_simp [hR.ne'] <;> ring

theorem needle_kernel_interval {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (∫ x : ℝ in a..b, k^2/(Real.sqrt (k^2+x^2))^3) =
      b/Real.sqrt (k^2+b^2) - a/Real.sqrt (k^2+a^2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => needle_kernel_deriv hk x)
  apply Continuous.intervalIntegrable
  apply Continuous.div
  · exact continuous_const
  · fun_prop
  · intro x
    dsimp
    positivity

private theorem needle_mass_primitive_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun z : ℝ => z*Real.sqrt (k^2+z^2) -
      k^2*Real.log (z+Real.sqrt (k^2+z^2))) (2*x^2/Real.sqrt (k^2+x^2)) x := by
  let R := Real.sqrt (k^2+x^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < x+R := add_pos_of_nonneg_of_pos hx hR
  have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
  have hd := needle_root_deriv hk x
  convert ((hasDerivAt_id x).mul hd).sub
    ((hasDerivAt_const x (k^2)).mul (((hasDerivAt_id x).add hd).log hp.ne')) using 1
  · funext z; rfl
  · change 2*x^2/R =
      1*R+x*(x/R) - (0*Real.log (x+R) + k^2*((1+x/R)/(x+R)))
    rw [show k^2 = R^2-x^2 by linarith only [hR2]]
    field_simp [hp.ne', hR.ne'] <;> ring

theorem needle_kernel_mass_exact {k : ℝ} (hk : 0 < k) :
    (∫ x : ℝ in 0..1, 2*x^2/Real.sqrt (k^2+x^2)) =
      Real.sqrt (1+k^2) - k^2*Real.log ((1+Real.sqrt (1+k^2))/k) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun x hx => needle_mass_primitive_deriv hk x
      (show 0 ≤ x from (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hx).1))
    (show IntervalIntegrable (fun x : ℝ => 2*x^2/Real.sqrt (k^2+x^2)) volume 0 1 by
      apply Continuous.intervalIntegrable
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro x
        dsimp
        positivity)
  rw [Real.log_div (by positivity) hk.ne']
  simp [Real.sqrt_sq hk.le, add_comm (k^2) 1, mul_sub] at h ⊢
  linarith only [h]
```
