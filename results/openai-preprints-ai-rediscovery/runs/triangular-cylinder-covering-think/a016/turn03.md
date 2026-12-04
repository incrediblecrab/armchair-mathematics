```lean
open scoped ENNReal

private theorem plank_maximal_interval {B : Set ℝ} (hB : IsOpen B)
    (hfin : volume B ≠ ⊤) {x : ℝ} (hx : x ∈ B) :
    ∃ l r : ℝ, x ∈ Ioo l r ∧ Ioo l r ⊆ B ∧
      ∀ a b : ℝ, Ioo a b ⊆ B → (Ioo l r ∩ Ioo a b).Nonempty →
        l ≤ a ∧ b ≤ r := by
  let J : Set (ℝ × ℝ) := {p | x ∈ Ioo p.1 p.2 ∧ Ioo p.1 p.2 ⊆ B}
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hB x hx
  have hj₀ : (x-e, x+e) ∈ J := by
    refine ⟨⟨sub_lt_self _ he, lt_add_of_pos_right _ he⟩, ?_⟩
    intro z hz
    change x-e < z ∧ z < x+e at hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hJ : J.Nonempty := ⟨_, hj₀⟩
  have hlen (p : ℝ × ℝ) (hp : p ∈ J) : p.2-p.1 ≤ (volume B).toReal := by
    have hp' : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hp.1.1.trans hp.1.2).le
    simpa only [Real.volume_Ioo, ENNReal.toReal_ofReal hp'] using
      ENNReal.toReal_mono hfin (measure_mono hp.2)
  have hL : BddBelow (Prod.fst '' J) := by
    refine ⟨x-(volume B).toReal, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith only [hlen p hp, hp.1.2]
  have hR : BddAbove (Prod.snd '' J) := by
    refine ⟨x+(volume B).toReal, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith only [hlen p hp, hp.1.1]
  let l := sInf (Prod.fst '' J)
  let r := sSup (Prod.snd '' J)
  have bounds {p : ℝ × ℝ} (hp : p ∈ J) : l ≤ p.1 ∧ p.2 ≤ r :=
    ⟨csInf_le hL ⟨p, hp, rfl⟩, le_csSup hR ⟨p, hp, rfl⟩⟩
  have hxl : l < x := (bounds hj₀).1.trans_lt (sub_lt_self _ he)
  have hxr : x < r := (lt_add_of_pos_right _ he).trans_le (bounds hj₀).2
  have hsub : Ioo l r ⊆ B := by
    intro z hz
    rcases le_total z x with hz' | hz'
    · have h : ∃ p ∈ J, p.1 < z := by
        by_contra! hn
        apply hz.1.not_ge
        apply le_csInf (hJ.image Prod.fst)
        rintro _ ⟨p, hp, rfl⟩
        exact hn p hp
      obtain ⟨p, hp, hzp⟩ := h
      exact hp.2 ⟨hzp, hz'.trans_lt hp.1.2⟩
    · have h : ∃ p ∈ J, z < p.2 := by
        by_contra! hn
        apply hz.2.not_ge
        apply csSup_le (hJ.image Prod.snd)
        rintro _ ⟨p, hp, rfl⟩
        exact hn p hp
      obtain ⟨p, hp, hzp⟩ := h
      exact hp.2 ⟨hp.1.1.trans_le hz', hzp⟩
  refine ⟨l, r, ⟨hxl, hxr⟩, hsub, ?_⟩
  rintro a b hab ⟨t, ht, ht'⟩
  have hm : (min l a, max r b) ∈ J := by
    refine ⟨⟨(min_le_left _ _).trans_lt hxl, hxr.trans_le (le_max_left _ _)⟩, ?_⟩
    intro z hz
    change min l a < z ∧ z < max r b at hz
    rcases le_total z t with hzt | htz
    · rcases min_lt_iff.mp hz.1 with h | h
      · exact hsub ⟨h, hzt.trans_lt ht.2⟩
      · exact hab ⟨h, hzt.trans_lt ht'.2⟩
    · rcases lt_max_iff.mp hz.2 with h | h
      · exact hsub ⟨ht.1.trans_le htz, h⟩
      · exact hab ⟨ht'.1.trans_le htz, h⟩
  exact ⟨(bounds hm).1.trans (min_le_right _ _),
    (le_max_right _ _).trans (bounds hm).2⟩

theorem plank_compact_borel_to_finite_intervals
    {X ι : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (D : ι → Set ℝ) (cap : ι → ℝ≥0∞)
    (hcap : ∀ i, volume (D i) < cap i)
    (hc : ∀ z ∈ K, ∃ i, f i z ∈ D i) :
    ∃ s : Finset (ι × ℝ × ℝ),
      (∀ z ∈ K, ∃ p ∈ s, f p.1 z ∈ Ioo p.2.1 p.2.2) ∧
      (∀ p ∈ s, p.2.1 < p.2.2) ∧
      ∀ i, (∑ p ∈ s.filter (fun p => p.1 = i),
        ENNReal.ofReal (p.2.2-p.2.1)) < cap i := by
  classical
  have hopen (i : ι) : ∃ O : Set ℝ, D i ⊆ O ∧ IsOpen O ∧ volume O < cap i := by
    first
    | exact (D i).exists_isOpen_lt_of_lt (hcap i)
    | obtain ⟨O, h₁, h₂, h₃⟩ := (D i).exists_isOpen_lt_of_lt (hcap i)
      exact ⟨O, h₂, h₁, h₃⟩
    | exact?
  choose O hDO hO hprice using hopen
  let good (p : ι × ℝ × ℝ) : Prop :=
    p.2.1 < p.2.2 ∧ Ioo p.2.1 p.2.2 ⊆ O p.1 ∧
    ∀ a b : ℝ, Ioo a b ⊆ O p.1 →
      (Ioo p.2.1 p.2.2 ∩ Ioo a b).Nonempty → p.2.1 ≤ a ∧ b ≤ p.2.2
  let Γ := {p : ι × ℝ × ℝ // good p}
  let U (g : Γ) : Set X := f g.val.1 ⁻¹' Ioo g.val.2.1 g.val.2.2
  have hU (g : Γ) : IsOpen (U g) := isOpen_Ioo.preimage (hf _)
  have hcov : K ⊆ ⋃ g : Γ, U g := by
    intro z hz
    obtain ⟨i, hi⟩ := hc z hz
    have hfin : volume (O i) ≠ ⊤ := ((hprice i).trans_le le_top).ne
    obtain ⟨a, b, hz', hsub, hmax⟩ :=
      plank_maximal_interval (hO i) hfin (hDO i hi)
    let g : Γ := ⟨(i, a, b), hz'.1.trans hz'.2, hsub, hmax⟩
    exact Set.mem_iUnion.mpr ⟨g, hz'⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hU hcov
  let s := T.image (fun g : Γ => g.val)
  have hs {p : ι × ℝ × ℝ} (hp : p ∈ s) : good p := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    exact g.property
  refine ⟨s, ?_, fun p hp => (hs hp).1, ?_⟩
  · intro z hz
    obtain ⟨g, hg, hz'⟩ := Set.mem_iUnion₂.mp (hT hz)
    exact ⟨g.val, Finset.mem_image.mpr ⟨g, hg, rfl⟩, hz'⟩
  · intro i
    let v := s.filter (fun p => p.1 = i)
    have hidx {p} (hp : p ∈ v) : p.1 = i := (Finset.mem_filter.mp hp).2
    have hv {p} (hp : p ∈ v) : good p := hs (Finset.mem_filter.mp hp).1
    have hsub {p} (hp : p ∈ v) : Ioo p.2.1 p.2.2 ⊆ O i := by
      simpa only [← hidx hp] using (hv hp).2.1
    have hdis : (↑v : Set (ι × ℝ × ℝ)).PairwiseDisjoint
        (fun p => Ioo p.2.1 p.2.2) := by
      intro p hp q hq hne
      apply Set.disjoint_left.mpr
      intro x hxp hxq
      have h₁ := (hv hp).2.2 q.2.1 q.2.2
        (by rw [hidx hp]; exact hsub hq) ⟨x, hxp, hxq⟩
      have h₂ := (hv hq).2.2 p.2.1 p.2.2
        (by rw [hidx hq]; exact hsub hp) ⟨x, hxq, hxp⟩
      exact hne (Prod.ext ((hidx hp).trans (hidx hq).symm)
        (Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)))
    calc
      _ = volume (⋃ p ∈ v, Ioo p.2.1 p.2.2) := by
        change (∑ p ∈ v, ENNReal.ofReal (p.2.2-p.2.1)) = _
        rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_Ioo)]
        simp only [Real.volume_Ioo]
      _ ≤ volume (O i) := measure_mono (by
        intro x hx
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
        exact hsub hp hxp)
      _ < cap i := hprice i
```
