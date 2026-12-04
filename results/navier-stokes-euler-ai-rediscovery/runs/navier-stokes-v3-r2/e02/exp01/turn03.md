```lean
private theorem enstrophy_increment {y dy q : ℝ → ℝ} {T s b θ : ℝ}
    (hTs : T ≤ s) (hsb : s ≤ b)
    (hy : ContinuousOn y (Icc s b))
    (hder : ∀ a ∈ Ioo s b, HasDerivAt y (dy a) a)
    (hi : IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (hdiff : ∀ a ∈ Ioo s b, y a < θ → dy a ≤ q a)
    (hlo : ∀ a ∈ Ioo s b, y a < θ) :
    y b - y s ≤ ∫ x in Ioi T, q x := by
  have hsub : Ioc s b ⊆ Ioi T := fun _ ha => hTs.trans_lt ha.1
  have hqi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsb).mpr (hq.mono_set hsub)
  have heq : Ioo s b =ᵐ[volume] Icc s b := Ioo_ae_eq_Icc
  have hmem : ∀ᵐ x ∂volume.restrict (Icc s b), x ∈ Ioo s b := by
    rw [← Measure.restrict_congr_set heq]
    exact ae_restrict_mem measurableSet_Ioo
  have hle : dy ≤ᵐ[volume.restrict (Icc s b)] q := by
    filter_upwards [hmem] with x hx using hdiff x hx (hlo x hx)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi T)] q := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))]
      with x hx using hq₀ x hx
  calc
    y b - y s = ∫ x in s..b, dy x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hy hder hi).symm
    _ ≤ ∫ x in s..b, q x := intervalIntegral.integral_mono_ae_restrict hsb hi hqi hle
    _ = ∫ x in Ioc s b, q x := intervalIntegral.integral_of_le hsb
    _ ≤ ∫ x in Ioi T, q x :=
      setIntegral_mono_set hq hnon (Filter.Eventually.of_forall fun x hx => hsub hx)

#check integrable_one_add_norm
#check integrable_rpow_neg_one_add_norm
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.IntegrableOn.integrable_indicator
#check MeasureTheory.tendsto_integral_filter_of_dominated_convergence
```
