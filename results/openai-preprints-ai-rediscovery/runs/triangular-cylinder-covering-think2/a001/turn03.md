```lean
open scoped ENNReal in
theorem slice_offset_interval_refinement
    {E ι : Type*} [TopologicalSpace E] {Q : Set E} (hc : IsCompact Q)
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i))
    (B : ι → Set ℝ) (budget : ι → ℝ≥0∞)
    (hbudget : ∀ i, volume (B i) < budget i)
    (hcover : ∀ x ∈ Q, ∃ i, f i x ∈ B i) :
    ∃ s : ι → Finset (ℝ × ℝ),
      (∀ i, ∀ p ∈ s i, p.1 < p.2) ∧
      (∀ x ∈ Q, ∃ i, ∃ p ∈ s i, f i x ∈ Ioo p.1 p.2) ∧
      (∀ i, ∑ p ∈ s i, ENNReal.ofReal (p.2 - p.1) < budget i) := by
  classical
  have hmajor (i : ι) :
      ∃ O : Set ℝ, B i ⊆ O ∧ IsOpen O ∧ volume O < budget i := by
    first
    | exact (B i).exists_isOpen_lt_of_lt volume (hbudget i)
    | exact (B i).exists_isOpen_lt_of_lt (hbudget i)
    | exact?
  choose O hBO hOo hOb using hmajor
  have hbound (i : ι) : ∃ l r : ℝ, ∀ x ∈ Q, f i x ∈ Ioo l r := by
    obtain ⟨a, ha⟩ := (hc.image (hf i)).bddBelow
    obtain ⟨b, hb⟩ := (hc.image (hf i)).bddAbove
    refine ⟨a - 1, b + 1, fun x hx => ?_⟩
    have hl : a ≤ f i x := ha ⟨x, hx, rfl⟩
    have hr : f i x ≤ b := hb ⟨x, hx, rfl⟩
    exact ⟨by linarith, by linarith⟩
  choose l r hlr using hbound
  let U (i : ι) := O i ∩ Ioo (l i) (r i)
  have hU (i : ι) : IsOpen (U i) := (hOo i).inter isOpen_Ioo
  let G (i : ι) (p : ℝ × ℝ) : Prop :=
    p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U i ∧ p.1 ∉ U i ∧ p.2 ∉ U i
  have hcomponent (i : ι) (v : ℝ) (hv : v ∈ U i) :
      ∃ p : ℝ × ℝ, G i p ∧ v ∈ Ioo p.1 p.2 := by
    let A := (U i)ᶜ ∩ Iic v
    let C := (U i)ᶜ ∩ Ici v
    have hAn : A.Nonempty :=
      ⟨l i, fun h => (lt_irrefl (l i)) h.2.1, hv.2.1.le⟩
    have hCn : C.Nonempty :=
      ⟨r i, fun h => (lt_irrefl (r i)) h.2.2, hv.2.2.le⟩
    have hAb : BddAbove A := ⟨v, fun _ h => h.2⟩
    have hCb : BddBelow C := ⟨v, fun _ h => h.2⟩
    have hAc : IsClosed A := (hU i).isClosed_compl.inter isClosed_Iic
    have hCc : IsClosed C := (hU i).isClosed_compl.inter isClosed_Ici
    have ha : sSup A ∈ A := by
      first | exact hAc.csSup_mem hAn hAb | exact hAc.csSup_mem hAb hAn | exact?
    have hb : sInf C ∈ C := by
      first | exact hCc.csInf_mem hCn hCb | exact hCc.csInf_mem hCb hCn | exact?
    have hav : sSup A < v :=
      lt_of_le_of_ne ha.2 (fun he => ha.1 (he.symm ▸ hv))
    have hvb : v < sInf C :=
      lt_of_le_of_ne hb.2 (fun he => hb.1 (he ▸ hv))
    refine ⟨(sSup A, sInf C), ⟨hav.trans hvb, ?_, ha.1, hb.1⟩, hav, hvb⟩
    intro y hy
    by_contra hn
    rcases le_total y v with h | h
    · exact (not_le_of_gt hy.1) (le_csSup hAb (show y ∈ A from ⟨hn, h⟩))
    · exact (not_le_of_gt hy.2) (csInf_le hCb (show y ∈ C from ⟨hn, h⟩))
  have huniq (i : ι) {p q : ℝ × ℝ} (hp : G i p) (hq : G i q)
      {v : ℝ} (hv : v ∈ Ioo p.1 p.2) (hv' : v ∈ Ioo q.1 q.2) : p = q := by
    apply Prod.ext
    · apply le_antisymm
      · exact le_of_not_gt fun h => hp.2.2.1 (hq.2.1 ⟨h, hv.1.trans hv'.2⟩)
      · exact le_of_not_gt fun h => hq.2.2.1 (hp.2.1 ⟨h, hv'.1.trans hv.2⟩)
    · apply le_antisymm
      · exact le_of_not_gt fun h => hq.2.2.2 (hp.2.1 ⟨hv.1.trans hv'.2, h⟩)
      · exact le_of_not_gt fun h => hp.2.2.2 (hq.2.1 ⟨hv'.1.trans hv.2, h⟩)
  let V (j : ι × ℝ × ℝ) : Set E :=
    if G j.1 j.2 then f j.1 ⁻¹' Ioo j.2.1 j.2.2 else ∅
  have hVo (j : ι × ℝ × ℝ) : IsOpen (V j) := by
    by_cases h : G j.1 j.2
    · simpa only [V, if_pos h] using isOpen_Ioo.preimage (hf j.1)
    · simp [V, h]
  have hQV : Q ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨p, hp, hv⟩ := hcomponent i (f i x) ⟨hBO i hi, hlr i x hx⟩
    exact Set.mem_iUnion.mpr ⟨(i, p), by simpa [V, hp] using hv⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hVo hQV
  let s (i : ι) := (t.image Prod.snd).filter (G i)
  have hsG (i : ι) {p : ℝ × ℝ} (hp : p ∈ s i) : G i p :=
    (Finset.mem_filter.mp hp).2
  refine ⟨s, fun i p hp => (hsG i hp).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hjt, hxj⟩ := Set.mem_iUnion.mp hj
    by_cases hg : G j.1 j.2
    · exact ⟨j.1, j.2, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, hjt, rfl⟩, hg⟩, by simpa [V, hg] using hxj⟩
    · simp [V, hg] at hxj
  · intro i
    have hd : (↑(s i) : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
      intro p hp q hq hne
      exact Set.disjoint_left.mpr fun v hv hv' =>
        hne (huniq i (hsG i hp) (hsG i hq) hv hv')
    have hm : ∀ p ∈ s i, MeasurableSet (Ioo p.1 p.2) := fun _ _ => measurableSet_Ioo
    have he : volume (⋃ p ∈ s i, Ioo p.1 p.2) =
        ∑ p ∈ s i, volume (Ioo p.1 p.2) := by
      first | apply measure_biUnion_finset <;> assumption | exact?
    calc
      _ = ∑ p ∈ s i, volume (Ioo p.1 p.2) := by simp only [Real.volume_Ioo]
      _ = volume (⋃ p ∈ s i, Ioo p.1 p.2) := he.symm
      _ ≤ volume (O i) := measure_mono (by
        intro v hv
        obtain ⟨p, hvp⟩ := Set.mem_iUnion.mp hv
        obtain ⟨hp, hv'⟩ := Set.mem_iUnion.mp hvp
        exact ((hsG i hp).2.1 hv').1)
      _ < budget i := hOb i
```
