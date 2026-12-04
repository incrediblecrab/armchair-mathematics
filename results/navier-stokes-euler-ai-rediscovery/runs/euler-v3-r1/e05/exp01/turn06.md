```lean
namespace SwirlBox

noncomputable def boxMeasure (a b h : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc a b)).prod
    ((volume : Measure ℝ).restrict (Ioc 0 h))

theorem box_integrable {a b h : ℝ} {D : ℝ × ℝ → ℝ}
    (cD : ContinuousOn D (Icc a b ×ˢ Icc 0 h)) :
    Integrable D (boxMeasure a b h) := by
  rw [boxMeasure, Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) cD).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem box_ae (a b h : ℝ) :
    ∀ᵐ x ∂boxMeasure a b h, x ∈ Icc a b ×ˢ Icc 0 h := by
  rw [boxMeasure, Measure.prod_restrict]
  exact (ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ hx =>
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hx

theorem radial_faces {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    {A D : ℝ × ℝ → ℝ} (cD : ContinuousOn D (Icc a b ×ˢ Icc 0 h))
    (dA : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h,
      HasDerivAt (fun s => A (s,z)) (D (r,z)) r) :
    (∫ x, D x ∂boxMeasure a b h) = ∫ z in 0..h, A (b,z) - A (a,z) := by
  have iD := box_integrable cD
  rw [boxMeasure] at iD ⊢
  rw [integral_prod _ iD, integral_integral_swap (f := fun r z => D (r,z)) iD,
    intervalIntegral.integral_of_le hh]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have hz' := Ioc_subset_Icc_self hz
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => A (r,z))
  · rw [uIcc_of_le hab]
    exact fun r hr => dA r hr z hz'
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact cD.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hr, hz'⟩

theorem vertical_faces {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    {B D : ℝ × ℝ → ℝ} (cD : ContinuousOn D (Icc a b ×ˢ Icc 0 h))
    (dB : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h,
      HasDerivAt (fun s => B (r,s)) (D (r,z)) z) :
    (∫ x, D x ∂boxMeasure a b h) = ∫ r in a..b, B (r,h) - B (r,0) := by
  have iD := box_integrable cD
  rw [boxMeasure] at iD ⊢
  rw [integral_prod _ iD, intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hr' := Ioc_subset_Icc_self hr
  rw [← intervalIntegral.integral_of_le hh]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => B (r,z))
  · rw [uIcc_of_le hh]
    exact fun z hz => dB r hr' z hz
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    exact cD.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hr', hz⟩

theorem balance_faces {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    {A B Ar Bz T : ℝ × ℝ → ℝ}
    (cr : ContinuousOn Ar (Icc a b ×ˢ Icc 0 h))
    (cz : ContinuousOn Bz (Icc a b ×ˢ Icc 0 h))
    (dA : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h,
      HasDerivAt (fun s => A (s,z)) (Ar (r,z)) r)
    (dB : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h,
      HasDerivAt (fun s => B (r,s)) (Bz (r,z)) z)
    (bal : ∀ x ∈ Icc a b ×ˢ Icc 0 h, T x + Ar x + Bz x = 0) :
    (∫ x, T x ∂boxMeasure a b h) =
      -((∫ z in 0..h, A (b,z) - A (a,z)) +
        (∫ r in a..b, B (r,h) - B (r,0))) := by
  calc
    _ = ∫ x, -(Ar x + Bz x) ∂boxMeasure a b h :=
      integral_congr_ae ((box_ae a b h).mono fun x hx => by linarith only [bal x hx])
    _ = _ := by
      rw [integral_neg, integral_add (box_integrable cr) (box_integrable cz),
        radial_faces hab hh cr dA, vertical_faces hab hh cz dB]

end SwirlBox
```
