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
    calc
      _ = volume (f ⁻¹' (S ∩ stripeBox h)) := by rw [Set.preimage_inter, hf.2]
      _ = _ := hf.1.measure_preimage (hS.inter (B h)).nullMeasurableSet
  simp only [stripeMass, Measure.add_apply, Measure.restrict_apply (hf.1.measurable hS),
    Measure.restrict_apply hS, H]

private def stripeAB (p : StripeSpace) : StripeSpace := ((p.1.2,p.1.1),p.2)
private def stripeBC (p : StripeSpace) : StripeSpace := ((p.1.1,p.2),p.1.2)
private def stripeCD (p : StripeSpace) : StripeSpace := (p.1,1-p.1.1-p.1.2-p.2)

private lemma stripeAB_sym : stripeSym stripeAB := by
  constructor
  · exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).prod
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
    have B := (MeasurePreserving.id V).prod (Measure.measurePreserving_swap (μ := V) (ν := V))
    exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc A).comp (B.comp A)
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

private def stripeOpp := stripeBC ∘ stripeCD ∘ stripeAB ∘ stripeBC

private lemma stripeOpp_sym : stripeSym stripeOpp :=
  stripeSym_comp stripeBC_sym (stripeSym_comp stripeCD_sym (stripeSym_comp stripeAB_sym stripeBC_sym))

private lemma stripeOpp_fst (p : StripeSpace) :
    (stripeOpp p).1 = (p.2,1-p.1.1-p.1.2-p.2) := by
  rcases p with ⟨⟨a,b⟩,c⟩
  change (c,1-c-a-b) = (c,1-a-b-c)
  congr 1 <;> ring

private def stripeTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 (1/2) ∧ p.2 ∈ Ico 0 (1/2-p.1)}

private lemma stripeTriangle_meas : MeasurableSet stripeTriangle := by
  apply (measurable_fst measurableSet_Ioc).inter
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))

private lemma stripeTriangle_volume : volume stripeTriangle = ENNReal.ofReal (1/8) := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply stripeTriangle_meas]
  have F : ∀ a : ℝ, volume (Prod.mk a ⁻¹' stripeTriangle) =
      (Ioc (0:ℝ) (1/2)).indicator (fun a => ENNReal.ofReal (1/2-a)) a := by
    intro a
    by_cases ha : a ∈ Ioc (0:ℝ) (1/2)
    · rw [indicator_of_mem ha]
      have h : Prod.mk a ⁻¹' stripeTriangle = Ico 0 (1/2-a) := by
        ext t
        change (_ ∧ _) ↔ _
        simp only [ha,true_and]
        rfl
      rw [h, Real.volume_Ico, sub_zero]
    · rw [indicator_of_notMem ha]
      have h : Prod.mk a ⁻¹' stripeTriangle = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ha hx.1)
      rw [h, measure_empty]
  simp_rw [F]
  rw [lintegral_indicator measurableSet_Ioc]
  have hI : IntervalIntegrable (fun a : ℝ => 1/2-a) volume 0 (1/2) :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (1/2))] (fun a : ℝ => 1/2-a) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1/2))]
      with a ha using sub_nonneg.mpr ha.2
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_sub continuous_const.intervalIntegrable
      continuous_id.intervalIntegrable, intervalIntegral.integral_const, integral_id]
  norm_num
```
