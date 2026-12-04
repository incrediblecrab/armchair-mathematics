```lean
open Set MeasureTheory

private def stripeAff (k t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (k*p.1+t,p.2)

private lemma stripeAff_meas (k t : ℝ) : Measurable (stripeAff k t) := by
  unfold stripeAff
  fun_prop

private lemma stripeAff_pre (k t : ℝ) (hk : k ≠ 0) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    volume (stripeAff k t ⁻¹' S) = ENNReal.ofReal |k⁻¹| * volume S := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm ((stripeAff_meas k t) hS),
    Measure.prod_apply_symm hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  let T := (fun x : ℝ => (x,y)) ⁻¹' S
  have hT : MeasurableSet T :=
    (show Continuous (fun x : ℝ => (x,y)) by fun_prop).measurable hS
  change volume ((fun x : ℝ => k*x) ⁻¹' ((fun x : ℝ => x+t) ⁻¹' T)) =
    ENNReal.ofReal |k⁻¹| * volume T
  rw [Real.volume_preimage_mul_left hk,
    (measurePreserving_add_right volume t).measure_preimage hT.nullMeasurableSet]

private lemma stripeSwap_pre (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume (Prod.swap ⁻¹' S) = volume S :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).measure_preimage
    hS.nullMeasurableSet

private def stripeCT (p : ℝ × ℝ) : ℝ × ℝ := (2*(p.1+p.2)-1,p.1-p.2)

private lemma stripeCT_pre (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    volume (stripeCT ⁻¹' C) = ENNReal.ofReal (1/4) * volume C := by
  let A := fun p : ℝ × ℝ => (p.1+p.2,p.2)
  let B := fun p : ℝ × ℝ => (p.1,p.1+p.2)
  have hA : MeasurePreserving A volume volume :=
    measurePreserving_add_prod (volume : Measure ℝ) volume
  have hB : MeasurePreserving B volume volume :=
    measurePreserving_prod_add (volume : Measure ℝ) volume
  let T := stripeAff 2 (-1) ⁻¹' C
  have hT : MeasurableSet T := stripeAff_meas _ _ hC
  let R := Prod.swap ⁻¹' (B ⁻¹' T)
  have hR : MeasurableSet R := measurable_swap (hB.measurable hT)
  have he : stripeCT ⁻¹' C = A ⁻¹' (Prod.swap ⁻¹' (stripeAff (-2) 0 ⁻¹' R)) := by
    ext p
    change (2*(p.1+p.2)-1,p.1-p.2) ∈ C ↔
      (2*(p.1+p.2)+(-1),p.1+p.2+((-2)*p.2+0)) ∈ C
    ring_nf
  rw [he,hA.measure_preimage (measurable_swap (stripeAff_meas _ _ hR)).nullMeasurableSet,
    stripeSwap_pre _ (stripeAff_meas _ _ hR),stripeAff_pre _ _ (by norm_num) _ hR,
    show volume R = volume T from (stripeSwap_pre _ (hB.measurable hT)).trans
      (hB.measure_preimage hT.nullMeasurableSet),
    show volume T = _ from stripeAff_pre _ _ (by norm_num) _ hC,
    ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  norm_num

private lemma stripe_side_sum (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume (S ∩ {p | 0 ≤ p.2}) + volume (S ∩ {p | p.2 ≤ 0}) ≤ volume S := by
  let A := S ∩ {p | 0 ≤ p.2}
  let B := S ∩ {p | p.2 ≤ 0}
  have hm : MeasurableSet B := hS.inter (measurableSet_le measurable_snd measurable_const)
  have hn : volume (A ∩ B) = 0 := by
    apply measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ))
    · intro p hp
      exact ⟨trivial,le_antisymm hp.2.2 hp.1.2⟩
    · rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, measure_singleton,mul_zero]
  change volume A + volume B ≤ volume S
  rw [← measure_union_add_inter A hm,hn,add_zero]
  exact measure_mono (union_subset (inter_subset_left) (inter_subset_left))
```
