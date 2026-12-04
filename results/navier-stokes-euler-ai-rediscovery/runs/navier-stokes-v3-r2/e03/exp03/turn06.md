```lean
private noncomputable def strainConv (k u : V → ℝ) (z : V) : ℝ :=
  ∫ x, k (z - x) * u x

private theorem strainConv_mass {k u : V → ℝ}
    (hk : Continuous k) (hu : Continuous u) (hki : Integrable k) (hui : Integrable u) :
    Integrable (strainConv k u) ∧
      (∫ z, strainConv k u z) = (∫ z, k z) * (∫ x, u x) := by
  have H : Integrable (fun p : V × V => k (p.2 - p.1) * u p.1)
      ((volume : Measure V).prod volume) := by
    refine (integrable_prod_iff ?_).2 ⟨?_, ?_⟩
    · exact ((hk.comp (continuous_snd.sub continuous_fst)).mul
        (hu.comp continuous_fst)).aestronglyMeasurable
    · filter_upwards with x
      have hx : Integrable (fun z : V => k (z - x)) := by
        first
        | simpa [Function.comp_def, sub_eq_add_neg] using
            hki.comp_measurePreserving (measurePreserving_add_right (volume : Measure V) (-x))
        | exact (integrable_sub_right_eq_self ..).mpr hki
        | exact?
      exact hx.mul_const (u x)
    · have hn (x : V) : (∫ z : V, ‖k (z - x) * u x‖) =
          (∫ z : V, ‖k z‖) * ‖u x‖ := by
        simp only [norm_mul, integral_mul_const,
          integral_sub_right_eq_self (fun z : V => ‖k z‖) x]
      change Integrable (fun x : V => ∫ z : V, ‖k (z - x) * u x‖)
      simpa only [hn] using hui.norm.const_mul (∫ z : V, ‖k z‖)
  refine ⟨H.integral_prod_right, ?_⟩
  change (∫ z, ∫ x, k (z - x) * u x) = _
  calc
    _ = ∫ x, ∫ z, k (z - x) * u x := (integral_integral_swap H).symm
    _ = ∫ x, (∫ z, k z) * u x := by
      simp only [integral_mul_const, integral_sub_right_eq_self]
    _ = _ := by rw [integral_const_mul]

-- k is a squared L²-normalized cutoff, e its squared gradient.
-- p, d, m are the potential, Dirichlet and mass densities of a test function.
private theorem strain_local_to_global {k e p d m : V → ℝ}
    (hk : Continuous k) (he : Continuous e) (hp : Continuous p)
    (hd : Continuous d) (hm : Continuous m)
    (ik : Integrable k) (ie : Integrable e) (ip : Integrable p)
    (id' : Integrable d) (im : Integrable m)
    (hk1 : (∫ z, k z) = 1)
    (hlocal : ∀ z, strainConv k p z ≤
      (strainConv k d z + strainConv e m z) / 2) :
    (∫ x, p x) - (∫ x, d x) / 2 ≤ (∫ z, e z) / 2 * ∫ x, m x := by
  obtain ⟨h₁, v₁⟩ := strainConv_mass hk hp ik ip
  obtain ⟨h₂, v₂⟩ := strainConv_mass hk hd ik id'
  obtain ⟨h₃, v₃⟩ := strainConv_mass he hm ie im
  have H := integral_mono h₁ ((h₂.add h₃).div_const 2) hlocal
  change (∫ z, strainConv k p z) ≤
    ∫ z, (strainConv k d z + strainConv e m z) / 2 at H
  rw [integral_div, integral_add h₂ h₃, v₁, v₂, v₃, hk1] at H
  linarith
```
