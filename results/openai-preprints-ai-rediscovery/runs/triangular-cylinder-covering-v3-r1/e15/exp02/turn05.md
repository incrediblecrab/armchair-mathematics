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
    field_simp [hR.ne']

private theorem needle_kernel_cont {k : ℝ} (hk : 0 < k) :
    Continuous (fun x : ℝ => k^2/(Real.sqrt (k^2+x^2))^3) := by
  have hR : Continuous (fun x : ℝ => Real.sqrt (k^2+x^2)) := by fun_prop
  exact (continuous_const : Continuous (fun _ : ℝ => k^2)).div (hR.pow 3)
    (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity : 0 < k^2+x^2)).ne')

private theorem needle_mass_integrand_cont {k : ℝ} (hk : 0 < k) :
    Continuous (fun x : ℝ => 2*x^2/Real.sqrt (k^2+x^2)) := by
  have hN : Continuous (fun x : ℝ => 2*x^2) := by fun_prop
  have hR : Continuous (fun x : ℝ => Real.sqrt (k^2+x^2)) := by fun_prop
  exact hN.div hR (fun x => (Real.sqrt_pos.mpr (by positivity : 0 < k^2+x^2)).ne')

theorem needle_kernel_interval {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (∫ x : ℝ in a..b, k^2/(Real.sqrt (k^2+x^2))^3) =
      b/Real.sqrt (k^2+b^2) - a/Real.sqrt (k^2+a^2) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => needle_kernel_deriv hk x)
    ((needle_kernel_cont hk).intervalIntegrable a b)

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
    ((needle_mass_integrand_cont hk).intervalIntegrable 0 1)
  rw [Real.log_div (by positivity) hk.ne']
  simp [Real.sqrt_sq hk.le, add_comm (k^2) 1, mul_sub] at h ⊢
  linarith only [h]

theorem needle_kernel_weighted_mass {k : ℝ} (hk : 0 < k) :
    (∫ x : ℝ in 0..1, (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3)) =
      Real.sqrt (1+k^2) - k^2*Real.log ((1+Real.sqrt (1+k^2))/k) := by
  have hW : Continuous (fun x : ℝ => (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3)) :=
    (show Continuous (fun x : ℝ => 1-x^2) by fun_prop).mul (needle_kernel_cont hk)
  have hI := hW.intervalIntegrable (μ := volume) 0 1
  have hJ := (needle_mass_integrand_cont hk).intervalIntegrable (μ := volume) 0 1
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (1-y^2)*(y/Real.sqrt (k^2+y^2)))
      ((1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3) - 2*x^2/Real.sqrt (k^2+x^2)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).mul
      (needle_kernel_deriv hk x)) using 1
    all_goals first | rfl | (change
      (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3) - 2*x^2/Real.sqrt (k^2+x^2) =
      (0 - ↑(2 : ℕ) * x^(2-1 : ℕ) * 1) * (x/Real.sqrt (k^2+x^2)) +
        (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3); ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun x _ => hd x) (hI.sub hJ)
  rw [intervalIntegral.integral_sub hI hJ, needle_kernel_mass_exact hk] at h
  have hz : (1-(1:ℝ)^2)*(1/Real.sqrt (k^2+1^2)) -
      (1-(0:ℝ)^2)*(0/Real.sqrt (k^2+0^2)) = 0 := by norm_num
  exact sub_eq_zero.mp (h.trans hz)

#check MeasureTheory.integral_integral_swap
#check MeasureTheory.Integrable.bdd_mul
#check MeasureTheory.Integrable.mono'
#check MeasureTheory.integral_indicator
#check MeasureTheory.integral_const
#check MeasureTheory.setIntegral_const
#check integral_Icc_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#check intervalIntegral.integral_pow
#check MeasureTheory.ae_restrict_mem
#check MeasureTheory.Measure.restrict_apply
#check MeasureTheory.integral_mono_ae
```
