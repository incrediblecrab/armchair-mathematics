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
  change (∫ r in Ioc a b, D (r,z)) = A (b,z) - A (a,z)
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => A (r,z))
  · rw [uIcc_of_le hab]
    exact fun r hr => dA r hr z hz'
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact cD.comp (f := fun r : ℝ => (r,z)) (continuousOn_id.prodMk continuousOn_const)
      fun r hr => ⟨hr, hz'⟩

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
  change (∫ z in Ioc 0 h, D (r,z)) = B (r,h) - B (r,0)
  rw [← intervalIntegral.integral_of_le hh]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => B (r,z))
  · rw [uIcc_of_le hh]
    exact fun z hz => dB r hr' z hz
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    exact cD.comp (f := fun z : ℝ => (r,z)) (continuousOn_const.prodMk continuousOn_id)
      fun z hz => ⟨hr', hz⟩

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

theorem differentiate_box {a b h t L : ℝ} {S : Set ℝ} (hS : S ∈ nhds t)
    {J T : ℝ → ℝ × ℝ → ℝ}
    (cJ : ∀ s ∈ S, ContinuousOn (J s) (Icc a b ×ˢ Icc 0 h))
    (cT : ContinuousOn (T t) (Icc a b ×ˢ Icc 0 h))
    (bound : ∀ x ∈ Icc a b ×ˢ Icc 0 h, ∀ s ∈ S, ‖T s x‖ ≤ L)
    (dt : ∀ x ∈ Icc a b ×ˢ Icc 0 h, ∀ s ∈ S,
      HasDerivAt (fun v => J v x) (T s x) s) :
    HasDerivAt (fun s => ∫ x, J s x ∂boxMeasure a b h)
      (∫ x, T t x ∂boxMeasure a b h) t := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := boxMeasure a b h)
    (F := J) (F' := T) (bound := fun _ => L) hS ?_
    (box_integrable (cJ t (mem_of_mem_nhds hS))) (box_integrable cT).aestronglyMeasurable
    ((box_ae a b h).mono fun x hx => bound x hx)
    (box_integrable (D := fun _ => L) continuousOn_const)
    ((box_ae a b h).mono fun x hx => dt x hx)).2
  filter_upwards [hS] with s hs using (box_integrable (cJ s hs)).aestronglyMeasurable

end SwirlBox
```
