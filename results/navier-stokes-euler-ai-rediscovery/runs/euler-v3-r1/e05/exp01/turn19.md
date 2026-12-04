```lean
namespace SwirlQuadrant

noncomputable def box (a b h : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc a b)).prod
    ((volume : Measure ℝ).restrict (Ioc 0 h))

abbrev quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

theorem cut_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S K : Set α} (mS : MeasurableSet S) (mK : MeasurableSet K) (sub : K ⊆ S)
    {f : α → ℝ} (off : ∀ x ∈ S, x ∉ K → f x = 0) :
    (∫ x in S, f x ∂μ) = ∫ x in K, f x ∂μ := by
  rw [← integral_indicator mS, ← integral_indicator mK]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hk : x ∈ K
  · simp [Set.indicator_of_mem, hk, sub hk]
  · by_cases hs : x ∈ S
    · simp [hk, hs, off x hs hk]
    · simp [hk, hs]

theorem box_int {a b h : ℝ} {D : ℝ × ℝ → ℝ}
    (cD : ContinuousOn D (Icc a b ×ˢ Icc 0 h)) : Integrable D (box a b h) := by
  rw [box, Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) cD).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem box_ae (a b h : ℝ) : ∀ᵐ x ∂box a b h, x ∈ Icc a b ×ˢ Icc 0 h := by
  rw [box, Measure.prod_restrict]
  exact (ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ hx =>
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hx

theorem radial_faces {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    {A D : ℝ × ℝ → ℝ} (cD : ContinuousOn D (Icc a b ×ˢ Icc 0 h))
    (dA : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h,
      HasDerivAt (fun s => A (s,z)) (D (r,z)) r) :
    (∫ x, D x ∂box a b h) = ∫ z in 0..h, A (b,z) - A (a,z) := by
  have iD := box_int cD
  rw [box] at iD ⊢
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
    (∫ x, D x ∂box a b h) = ∫ r in a..b, B (r,h) - B (r,0) := by
  have iD := box_int cD
  rw [box] at iD ⊢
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

theorem quadrant_balance {a b h t L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h)
    {S : Set ℝ} (hS : S ∈ nhds t) {J T : ℝ → ℝ × ℝ → ℝ}
    {A B Ar Bz : ℝ × ℝ → ℝ} {K : ℝ → ℝ}
    (cJ : ∀ s ∈ S, ContinuousOn (J s) (Icc a b ×ˢ Icc 0 h))
    (cT : ContinuousOn (T t) (Icc a b ×ˢ Icc 0 h))
    (bound : ∀ x ∈ Icc a b ×ˢ Icc 0 h, ∀ s ∈ S, ‖T s x‖ ≤ L)
    (dt : ∀ x ∈ Icc a b ×ˢ Icc 0 h, ∀ s ∈ S, HasDerivAt (fun v => J v x) (T s x) s)
    (cr : ContinuousOn Ar (Icc a b ×ˢ Icc 0 h))
    (cz : ContinuousOn Bz (Icc a b ×ˢ Icc 0 h))
    (dA : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h, HasDerivAt (fun s => A (s,z)) (Ar (r,z)) r)
    (dB : ∀ r ∈ Icc a b, ∀ z ∈ Icc 0 h, HasDerivAt (fun s => B (r,s)) (Bz (r,z)) z)
    (pde : ∀ x ∈ Icc a b ×ˢ Icc 0 h, T t x + Ar x + Bz x = 0)
    (sides : ∀ z ∈ Icc 0 h, A (b,z) = A (a,z))
    (top : ∀ r ∈ Icc a b, B (r,h) = 0)
    (equator : ∀ r ∈ Icc a b, B (r,0) = -K r)
    (offJ : ∀ s ∈ S, ∀ x ∈ quadrant, x ∉ Ioc a b ×ˢ Ioc 0 h → J s x = 0)
    (offK : ∀ r ∈ Ioi 0, r ∉ Ioc a b → K r = 0) :
    HasDerivAt (fun s => ∫ x in quadrant, J s x ∂(volume.prod volume))
      (-(∫ r in Ioi 0, K r)) t := by
  have dbox : HasDerivAt (fun s => ∫ x, J s x ∂box a b h)
      (∫ x, T t x ∂box a b h) t := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := box a b h)
      (F := J) (F' := T) (bound := fun _ => L) hS ?_
      (box_int (cJ t (mem_of_mem_nhds hS))) (box_int cT).aestronglyMeasurable
      ((box_ae a b h).mono fun x hx => bound x hx)
      (box_int (D := fun _ => L) continuousOn_const)
      ((box_ae a b h).mono fun x hx => dt x hx)).2
    filter_upwards [hS] with s hs using (box_int (cJ s hs)).aestronglyMeasurable
  have cutK : (∫ r in Ioi 0, K r) = ∫ r in a..b, K r := by
    rw [intervalIntegral.integral_of_le hab]
    exact cut_integral (S := Ioi (0 : ℝ)) (K := Ioc a b) (f := K)
      measurableSet_Ioi measurableSet_Ioc (fun _ hx => ha.trans hx.1) offK
  have sideZero : (∫ z in 0..h, A (b,z) - A (a,z)) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..h, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hh]
        exact fun z hz => sub_eq_zero.mpr (sides z hz)
      _ = 0 := by simp
  have vert : (∫ r in a..b, B (r,h) - B (r,0)) = ∫ r in a..b, K r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro r hr
    change B (r,h) - B (r,0) = K r
    rw [top r hr, equator r hr, sub_neg_eq_add, zero_add]
  have val : (∫ x, T t x ∂box a b h) = -(∫ r in Ioi 0, K r) := by
    calc
      _ = ∫ x, -(Ar x + Bz x) ∂box a b h :=
        integral_congr_ae ((box_ae a b h).mono fun x hx => by linarith only [pde x hx])
      _ = _ := by
        rw [integral_neg, integral_add (box_int cr) (box_int cz), radial_faces hab hh cr dA,
          vertical_faces hab hh cz dB, sideZero, zero_add, vert, cutK]
  rw [val] at dbox
  apply dbox.congr_of_eventuallyEq
  filter_upwards [hS] with s hs
  change (∫ x in quadrant, J s x ∂(volume.prod volume)) = ∫ x, J s x ∂box a b h
  rw [box, Measure.prod_restrict]
  exact cut_integral (S := quadrant) (K := Ioc a b ×ˢ Ioc (0 : ℝ) h) (f := J s)
    (measurableSet_Ioi.prod measurableSet_Ioi) (measurableSet_Ioc.prod measurableSet_Ioc)
    (fun x hx => ⟨ha.trans hx.1.1, hx.2.1⟩) (offJ s hs)

end SwirlQuadrant
```
