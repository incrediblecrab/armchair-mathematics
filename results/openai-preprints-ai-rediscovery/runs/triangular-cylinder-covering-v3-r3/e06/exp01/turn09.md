```lean
open Set MeasureTheory

private abbrev StripeSpace := (ℝ × ℝ) × ℝ

private def stripeBox (h : ℝ) : Set StripeSpace :=
  {p | p.1.1 ∈ Icc 0 h ∧ p.1.2 ∈ Icc 0 h ∧
       p.2 ∈ Icc 0 h ∧ 1-p.1.1-p.1.2-p.2 ∈ Icc 0 h}

private lemma stripeBox_meas (h : ℝ) : MeasurableSet (stripeBox h) := by
  have H (f : StripeSpace → ℝ) (hf : Continuous f) :
      MeasurableSet (f ⁻¹' Icc 0 h) := hf.measurable measurableSet_Icc
  exact (H _ (by fun_prop)).inter ((H _ (by fun_prop)).inter
    ((H _ (by fun_prop)).inter (H _ (by fun_prop))))

private noncomputable def stripeLen (h : ℝ) (p : ℝ × ℝ) : ENNReal := by
  classical
  exact if p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc 0 h then
    ENNReal.ofReal (min h (1-p.1-p.2) - max 0 (1-p.1-p.2-h)) else 0

private lemma stripeLen_meas (h : ℝ) : Measurable (stripeLen h) := by
  classical
  have H : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc 0 h} :=
    (measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc)
  exact Measurable.ite H (by fun_prop) measurable_const

private lemma stripeBox_fiber (h : ℝ) (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' stripeBox h) = stripeLen h p := by
  classical
  rcases p with ⟨a,b⟩
  unfold stripeLen
  dsimp only [Prod.fst, Prod.snd]
  by_cases H : a ∈ Icc 0 h ∧ b ∈ Icc 0 h
  · rw [if_pos H, ← Real.volume_Icc]
    congr 1
    ext c
    change (_ ∧ _ ∧ (0 ≤ c ∧ c ≤ h) ∧ (0 ≤ 1-a-b-c ∧ 1-a-b-c ≤ h)) ↔
      max 0 (1-a-b-h) ≤ c ∧ c ≤ min h (1-a-b)
    simp only [H.1, H.2, true_and, max_le_iff, le_min_iff]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · rw [if_neg H]
    have he : Prod.mk (a,b) ⁻¹' stripeBox h = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hc => H ⟨hc.1,hc.2.1⟩)
    rw [he,measure_empty]

private lemma stripeLen_pair_le (p : ℝ × ℝ) :
    stripeLen 1 p + stripeLen (1/2) p ≤ 1 := by
  classical
  let t := 1-p.1-p.2
  have H (h : ℝ) : stripeLen h p ≤
      ENNReal.ofReal (max 0 (min h t - max 0 (t-h))) := by
    unfold stripeLen
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact bot_le
  refine (add_le_add (H 1) (H (1/2))).trans ?_
  rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma stripeLen_pair_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b ≤ 1/2) : stripeLen 1 (a,b) + stripeLen (1/2) (a,b) = 1 := by
  classical
  have hh : a ∈ Icc (0:ℝ) (1/2) ∧ b ∈ Icc (0:ℝ) (1/2) :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  have h1 : a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  simp only [stripeLen, if_pos h1, if_pos hh]
  rw [min_eq_right (show 1-a-b ≤ 1 by linarith),
    min_eq_left (show 1/2 ≤ 1-a-b by linarith),
    max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ 1-a-b-1/2 by linarith), sub_zero,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1-a-b)+(1/2-(1-a-b-1/2)) = 1 by ring, ENNReal.ofReal_one]

private noncomputable def stripeMass : Measure StripeSpace :=
  volume.restrict (stripeBox 1) + volume.restrict (stripeBox (1/2))

private lemma stripeMass_pair (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass (Prod.fst ⁻¹' S) =
      ∫⁻ p in S, stripeLen 1 p + stripeLen (1/2) p := by
  have hB : MeasurableSet (Prod.fst ⁻¹' S : Set StripeSpace) := measurable_fst hS
  have F (h : ℝ) : volume ((Prod.fst ⁻¹' S) ∩ stripeBox h) =
      ∫⁻ p in S, stripeLen h p := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ,
      Measure.prod_apply (hB.inter (stripeBox_meas h)), ← lintegral_indicator hS]
    apply lintegral_congr
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, ← stripeBox_fiber]
      congr 1
      ext z
      change (p ∈ S ∧ (p,z) ∈ stripeBox h) ↔ (p,z) ∈ stripeBox h
      simp only [hp, true_and]
    · rw [Set.indicator_of_notMem hp]
      have he : Prod.mk p ⁻¹' ((Prod.fst ⁻¹' S) ∩ stripeBox h) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => hp hz.1)
      rw [he, measure_empty]
  rw [stripeMass, Measure.add_apply, Measure.restrict_apply hB,
    Measure.restrict_apply hB, F, F, lintegral_add_left (stripeLen_meas 1)]

private lemma stripeMass_pair_le (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass (Prod.fst ⁻¹' S) ≤ volume S := by
  rw [stripeMass_pair S hS, ← setLIntegral_one S]
  exact lintegral_mono stripeLen_pair_le

private lemma stripeMass_pair_eq (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hs : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1/2) :
    stripeMass (Prod.fst ⁻¹' S) = volume S := by
  rw [stripeMass_pair S hS, ← setLIntegral_one S]
  apply setLIntegral_congr_fun hS
  intro p hp
  exact stripeLen_pair_eq (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
```
