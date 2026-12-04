```lean
open Set MeasureTheory

private abbrev StripeSpace := (ℝ × ℝ) × ℝ

private def stripeBox (h : ℝ) : Set StripeSpace :=
  {p | p.1.1 ∈ Icc 0 h ∧ p.1.2 ∈ Icc 0 h ∧
       p.2 ∈ Icc 0 h ∧ 1-p.1.1-p.1.2-p.2 ∈ Icc 0 h}

private noncomputable def stripeMass : Measure StripeSpace :=
  volume.restrict (stripeBox 1) + volume.restrict (stripeBox (1/2))

private def stripeSym (f : StripeSpace → StripeSpace) : Prop :=
  MeasurePreserving f volume volume ∧ ∀ h, f ⁻¹' stripeBox h = stripeBox h

private lemma stripeSym_comp {f g : StripeSpace → StripeSpace}
    (hf : stripeSym f) (hg : stripeSym g) : stripeSym (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun h => ?_⟩
  rw [Set.preimage_comp, hf.2, hg.2]

private lemma stripeSym_apply {f : StripeSpace → StripeSpace}
    (hf : stripeSym f) {S : Set StripeSpace} (hS : MeasurableSet S) :
    stripeMass (f ⁻¹' S) = stripeMass S := by
  have B (h : ℝ) : MeasurableSet (stripeBox h) := by
    have H (g : StripeSpace → ℝ) (hg : Continuous g) :
        MeasurableSet (g ⁻¹' Icc 0 h) := hg.measurable measurableSet_Icc
    exact (H _ (by fun_prop)).inter ((H _ (by fun_prop)).inter
      ((H _ (by fun_prop)).inter (H _ (by fun_prop))))
  have H (h : ℝ) : volume ((f ⁻¹' S) ∩ stripeBox h) = volume (S ∩ stripeBox h) := by
    rw [← hf.2 h, ← Set.preimage_inter]
    exact hf.1.measure_preimage (hS.inter (B h)).nullMeasurableSet
  simp only [stripeMass, Measure.add_apply, Measure.restrict_apply (hf.1.measurable hS),
    Measure.restrict_apply hS, H]

private def stripeAB (p : StripeSpace) : StripeSpace := ((p.1.2,p.1.1),p.2)
private def stripeBC (p : StripeSpace) : StripeSpace := ((p.1.1,p.2),p.1.2)
private def stripeCD (p : StripeSpace) : StripeSpace := (p.1,1-p.1.1-p.1.2-p.2)

private lemma stripeAB_sym : stripeSym stripeAB := by
  constructor
  · exact (Measure.measurePreserving_swap (volume : Measure ℝ) (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-b-a-c ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ 1-a-b-c ∈ Icc 0 h)
    rw [show 1-b-a-c = 1-a-b-c by ring]
    tauto

private lemma stripeBC_sym : stripeSym stripeBC := by
  constructor
  · let V := (volume : Measure ℝ)
    have A := measurePreserving_prodAssoc V V V
    have B := (MeasurePreserving.id V).prod (Measure.measurePreserving_swap V V)
    exact A.symm.comp (B.comp A)
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-a-c-b ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ 1-a-b-c ∈ Icc 0 h)
    rw [show 1-a-c-b = 1-a-b-c by ring]
    tauto

private lemma stripeCD_sym : stripeSym stripeCD := by
  constructor
  · apply (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun p : ℝ × ℝ => fun c : ℝ => 1-p.1-p.2-c)
    · change Measurable (fun p : StripeSpace => 1-p.1.1-p.1.2-p.2)
      fun_prop
    · filter_upwards with p
      exact ((measurePreserving_add_left (volume : Measure ℝ) (1-p.1-p.2)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-a-b-(1-a-b-c) ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ _)
    rw [show 1-a-b-(1-a-b-c) = c by ring]
    tauto

#check MeasurePreserving.symm
#check Real.volume_stdSimplex
#check Real.volume_stdSimplex_pi
#check volume_stdSimplex
#check MeasureTheory.volume_stdSimplex
#check Measure.restrict_apply_univ
#check MeasureTheory.measure_union
#check Real.volume_Iio
#check Real.volume_Ico
#check MeasureTheory.measure_preimage_eq_of_measurePreserving
#check MeasureTheory.MeasurePreserving.id
```
