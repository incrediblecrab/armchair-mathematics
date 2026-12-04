```lean
def blockCutOverlay {V I : Type} [DecidableEq V] (F L : I → Finset V) :
    SimpleGraph V where
  Adj u v := ∃ i, (u ∈ L i ∧ v ∈ F i \ L i) ∨ (v ∈ L i ∧ u ∈ F i \ L i)
  symm := by
    constructor
    rintro u v ⟨i, h⟩
    exact ⟨i, h.symm⟩
  loopless := by
    constructor
    rintro u ⟨i, h | h⟩ <;> exact (Finset.mem_sdiff.mp h.2).2 h.1

/-- A computable first-moment certificate for choosing a balanced cut in every
block so that their overlay hits every candidate set. The cost uses only the
block intersections with the candidate; in particular a candidate taking more
than half of any block costs zero. -/
theorem balanced_block_cut_witness {V I : Type} [DecidableEq V] [Fintype I]
    (F : I → Finset V) (a : I → ℕ) (hbal : ∀ i, (F i).card = 2 * a i)
    (C : Finset (Finset V))
    (hbudget :
      (∑ S ∈ C, ∏ i : I, min ((F i).card.choose (a i))
        (2 * (F i \ S).card.choose (a i))) < ∏ i : I, (F i).card.choose (a i)) :
    ∃ L : I → Finset V, (∀ i, L i ⊆ F i ∧ (L i).card = a i) ∧
      ∀ S ∈ C, ∃ u ∈ S, ∃ v ∈ S, (blockCutOverlay F L).Adj u v := by
  classical
  let choices (i : I) := (F i).powersetCard (a i)
  let avoid (S : Finset V) (i : I) := (F i \ S).powersetCard (a i)
  let bad (S : Finset V) (i : I) :=
    choices i ∩ (avoid S i ∪ (avoid S i).image (fun T => F i \ T))
  have cost (S : Finset V) (i : I) :
      (bad S i).card ≤ min ((F i).card.choose (a i))
        (2 * (F i \ S).card.choose (a i)) := by
    apply le_min
    · calc
        _ ≤ (choices i).card := Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).1
        _ = _ := by simp [choices]
    · calc
        _ ≤ (avoid S i ∪ (avoid S i).image (fun T => F i \ T)).card :=
          Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2
        _ ≤ (avoid S i).card + ((avoid S i).image (fun T => F i \ T)).card :=
          Finset.card_union_le _ _
        _ ≤ (avoid S i).card + (avoid S i).card :=
          Nat.add_le_add_left Finset.card_image_le _
        _ = _ := by simp [avoid, two_mul]
  let allL := Fintype.piFinset choices
  let miss (S : Finset V) := Fintype.piFinset (bad S)
  have costS (S : Finset V) : (miss S).card ≤
      ∏ i : I, min ((F i).card.choose (a i)) (2 * (F i \ S).card.choose (a i)) := by
    change (Fintype.piFinset (bad S)).card ≤ _
    rw [Fintype.card_piFinset]
    first
    | exact Finset.prod_le_prod' (fun i _ => cost S i)
    | exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => cost S i)
  have hlt : (C.biUnion miss).card < allL.card := calc
    _ ≤ ∑ S ∈ C, (miss S).card := by
      first | exact Finset.card_biUnion_le | exact Finset.card_biUnion_le _ _
    _ ≤ ∑ S ∈ C, ∏ i : I, min ((F i).card.choose (a i))
        (2 * (F i \ S).card.choose (a i)) := Finset.sum_le_sum fun S _ => costS S
    _ < _ := by simpa [allL, choices, Fintype.card_piFinset] using hbudget
  obtain ⟨L, hL, hgood⟩ : ∃ L ∈ allL, L ∉ C.biUnion miss := by
    by_contra! h
    exact (not_le_of_gt hlt) (Finset.card_le_card h)
  have hLi (i : I) : L i ⊆ F i ∧ (L i).card = a i :=
    Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hL) i)
  refine ⟨L, hLi, ?_⟩
  intro S hS
  by_contra hind
  apply hgood
  refine Finset.mem_biUnion.mpr ⟨S, hS, Fintype.mem_piFinset.mpr ?_⟩
  intro i
  apply Finset.mem_inter.mpr
  refine ⟨Finset.mem_powersetCard.mpr (hLi i), ?_⟩
  by_cases hu : ∃ u ∈ S, u ∈ L i
  · obtain ⟨u, huS, huL⟩ := hu
    have hsub : F i \ L i ⊆ F i \ S := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, ?_⟩
      intro hvS
      exact hind ⟨u, huS, v, hvS, i, Or.inl ⟨huL, hv⟩⟩
    have hcard : (F i \ L i).card = a i := by
      rw [Finset.card_sdiff_of_subset (hLi i).1, hbal i, (hLi i).2]
      omega
    apply Finset.mem_union.mpr
    right
    refine Finset.mem_image.mpr
      ⟨F i \ L i, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    ext v
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, hn⟩
      by_contra h
      exact hn ⟨hv, h⟩
    · intro hv
      exact ⟨(hLi i).1 hv, fun h => h.2 hv⟩
  · apply Finset.mem_union.mpr
    left
    exact Finset.mem_powersetCard.mpr ⟨fun v hv =>
      Finset.mem_sdiff.mpr ⟨(hLi i).1 hv, fun h => hu ⟨v, h, hv⟩⟩, (hLi i).2⟩
```
