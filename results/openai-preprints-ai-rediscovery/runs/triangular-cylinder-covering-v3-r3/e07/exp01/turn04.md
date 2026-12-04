```lean
open Set MeasureTheory

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ

lemma ridgeChart_bound {R : Set RidgeXYZ} (hR : MeasurableSet R)
    {Q : RidgeXYZ → RidgePlane} (hQ : Measurable Q)
    {L : ℝ × RidgePlane → RidgeXYZ} (hL : MeasurePreserving L volume volume)
    (hQL : ∀ t p, Q (L (t,p)) = p)
    (hf : ∀ p : RidgePlane, volume {t : ℝ | L (t,p) ∈ R} ≤ 1)
    {E : Set RidgePlane} (hE : MeasurableSet E) :
    volume (R ∩ Q ⁻¹' E) ≤ volume E := by
  classical
  let C := R ∩ Q ⁻¹' E
  have hC : MeasurableSet C := hR.inter (hQ hE)
  calc
    volume (R ∩ Q ⁻¹' E) = volume (L ⁻¹' C) := by
      change volume C = volume (L ⁻¹' C)
      rw [← Measure.map_apply hL.measurable hC, hL.map_eq]
    _ = ∫⁻ p : RidgePlane, volume ((fun t : ℝ => (t,p)) ⁻¹' (L ⁻¹' C)) := by
      exact Measure.prod_apply_symm (hL.measurable hC)
    _ ≤ ∫⁻ p : RidgePlane, E.indicator (fun _ => (1 : ENNReal)) p := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        refine le_trans (measure_mono ?_) (hf p)
        intro t ht
        exact ht.1
      · have hempty : ((fun t : ℝ => (t,p)) ⁻¹' (L ⁻¹' C)) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          apply hp
          rw [← hQL t p]
          exact ht.2
        simp [hempty,hp]
    _ = volume E := by simp [lintegral_indicator hE]

lemma ridgeChart_shear (g : ℝ → RidgePlane) (hg : Measurable g) :
    MeasurePreserving (fun z : RidgeXYZ => (z.1, z.2 + g z.1)) volume volume := by
  let L := fun z : RidgeXYZ => (z.1, z.2 + g z.1)
  have hL : Measurable L :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hL, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hL hE]
  change ((volume : Measure ℝ).prod volume) (L ⁻¹' E) =
    ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hL hE), Measure.prod_apply hE]
  apply lintegral_congr
  intro t
  change volume ((fun p : RidgePlane => p + g t) ⁻¹' ((Prod.mk t) ⁻¹' E)) =
    volume ((Prod.mk t) ⁻¹' E)
  have hm : MeasurePreserving (fun p : RidgePlane => p + g t) volume volume := by
    first | exact measurePreserving_add_right volume (g t) | exact?
  have hEt : MeasurableSet ((Prod.mk t) ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  rw [← Measure.map_apply hm.measurable hEt, hm.map_eq]

lemma ridgeChart_cover {m : ℕ} {R : Set RidgeXYZ} (hmass : volume R = 1)
    (Q : Fin m → RidgeXYZ → RidgePlane) (E : Fin m → Set RidgePlane)
    (hcap : ∀ i, volume (R ∩ (Q i) ⁻¹' E i) ≤ volume (E i))
    (hcov : ∀ z ∈ R, ∃ i, Q i z ∈ E i) :
    (1 : ENNReal) ≤ ∑ i, volume (E i) := by
  calc
    1 = volume R := hmass.symm
    _ ≤ volume (⋃ i, R ∩ (Q i) ⁻¹' E i) := by
      apply measure_mono
      intro z hz
      obtain ⟨i,hi⟩ := hcov z hz
      exact Set.mem_iUnion.mpr ⟨i,hz,hi⟩
    _ ≤ ∑' i, volume (R ∩ (Q i) ⁻¹' E i) := measure_iUnion_le _
    _ = ∑ i, volume (R ∩ (Q i) ⁻¹' E i) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcap i)

#check MeasurableEquiv.prodAssoc
#check MeasurableEquiv.prodComm
#check MeasurePreserving.prod
#check measurePreserving_prodAssoc
#check measurePreserving_prodComm
#check volume_preserving_prodAssoc
#check volume_preserving_prodComm
```
