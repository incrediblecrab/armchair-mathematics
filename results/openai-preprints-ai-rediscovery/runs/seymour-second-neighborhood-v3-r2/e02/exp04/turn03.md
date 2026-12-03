```lean
namespace VertexDeletion

theorem dominating_cut {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (D : Finset V)
    (dom : ∀ x, ∃ a ∈ D, r a x) (v : V) (k : ℕ)
    (cut : (secondNeighbors r v ∩ D).card + k ≤ (firstNeighbors r v ∩ D).card) :
    k + 2 ≤ D.card ∧
      (D.card = k + 2 → ∃ p ∈ D, r p v ∧
        firstNeighbors r v ∩ D = D.erase p ∧ secondNeighbors r v ∩ D = {p}) := by
  let S := firstNeighbors r v ∩ D
  let T := secondNeighbors r v ∩ D
  let Z := D \ S
  change T.card + k ≤ S.card at cut
  have smem (x : V) : x ∈ S ↔ r v x ∧ x ∈ D := by
    classical
    simp [S, firstNeighbors]
  have sub : S ⊆ D := fun x hx => ((smem x).mp hx).2
  have split : Z.card + S.card = D.card := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨p, hp, hpv⟩ := dom v
  have hpZ : p ∈ Z := Finset.mem_sdiff.mpr
    ⟨hp, fun hs => hr.asymmetric hpv ((smem p).mp hs).1⟩
  have zpos : 0 < Z.card := Finset.card_pos.mpr ⟨p, hpZ⟩
  have reach {a b : V} (ha : a ∈ S) (hab : r a b) (hb : b ∈ Z) : b ∈ T := by
    obtain ⟨hva, _⟩ := (smem a).mp ha
    obtain ⟨hbD, hbS⟩ := Finset.mem_sdiff.mp hb
    apply Finset.mem_inter.mpr
    refine ⟨(template_mem_secondNeighbors r v b).mpr ⟨?_, ?_, a, hva, hab⟩, hbD⟩
    · rintro rfl
      exact hr.asymmetric hva hab
    · exact fun hvb => hbS ((smem b).mpr ⟨hvb, hbD⟩)
  have alt : 0 < T.card ∨ 3 ≤ Z.card := by
    by_cases h : 0 < T.card
    · exact Or.inl h
    right
    have predZ (z : V) (hz : z ∈ Z) : ∃ a ∈ Z, r a z := by
      obtain ⟨a, ha, haz⟩ := dom z
      refine ⟨a, Finset.mem_sdiff.mpr ⟨ha, ?_⟩, haz⟩
      exact fun haS => h (Finset.card_pos.mpr ⟨z, reach haS haz hz⟩)
    obtain ⟨a, ha, hap⟩ := predZ p hpZ
    obtain ⟨b, hb, hba⟩ := predZ a ha
    have ne {i j : V} (hij : r i j) : i ≠ j := by
      rintro rfl
      exact hr.loopless _ hij
    have hbp : b ≠ p := by
      rintro rfl
      exact hr.asymmetric hap hba
    have hsub : ({b, a, p} : Finset V) ⊆ Z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({b, a, p} : Finset V).card = 3 := by simp [ne hba, hbp, ne hap]
    exact hcard ▸ Finset.card_le_card hsub
  constructor
  · omega
  intro hsize
  have zcard : Z.card = 1 := by omega
  have tcard : T.card = 1 := by omega
  have hsing : ({p} : Finset V) = Z :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpZ) (by simp [zcard])
  refine ⟨p, hp, hpv, ?_, ?_⟩
  · change S = D.erase p
    ext x
    have hdiff : x ∈ Z ↔ x ∈ D ∧ x ∉ S := Finset.mem_sdiff
    rw [← hsing, Finset.mem_singleton] at hdiff
    have hSD : x ∈ S → x ∈ D := fun hx => sub hx
    rw [Finset.mem_erase]
    tauto
  · change T = {p}
    apply Finset.eq_of_subset_of_card_le _ (by simp [tcard])
    intro x hx
    rw [hsing]
    obtain ⟨ht, hd⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hd, fun hs =>
      ((template_mem_secondNeighbors r v x).mp ht).2.1 ((smem x).mp hs).1⟩

noncomputable def gapOne {V : Type} [Fintype V] (r : V → V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (firstNeighbors r v).card = (secondNeighbors r v).card + 1

theorem gapOne_bound_of_cut {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ a, r a x ∧
      (firstNeighbors r a).card = (secondNeighbors r a).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ x, x ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card) :
    4 ≤ (gapOne r).card ∧
      ((gapOne r).card = 4 → ∃ v ∉ gapOne r, ∃ p ∈ gapOne r, r p v ∧
        (firstNeighbors r v).card = (secondNeighbors r v).card + 2 ∧
        firstNeighbors r v ∩ gapOne r = (gapOne r).erase p ∧
        secondNeighbors r v ∩ gapOne r = {p}) := by
  let H := gapOne r
  have memH (a : V) : a ∈ H ↔
      (firstNeighbors r a).card = (secondNeighbors r a).card + 1 := by
    classical
    simp [H, gapOne]
  have dom (x : V) : ∃ a ∈ H, r a x := by
    obtain ⟨a, hax, h⟩ := cover x
    exact ⟨a, (memH a).mpr h, hax⟩
  obtain ⟨a, ha, _⟩ := dom (Classical.arbitrary V)
  change 4 ≤ H.card ∧ (H.card = 4 → _)
  by_cases large : 4 < H.card
  · exact ⟨large.le, by omega⟩
  have keep : ∃ x, x ∉ H := by
    by_contra! hall
    have sub : firstNeighbors r a ⊆ H := fun x _ => hall x
    obtain ⟨v, hv⟩ := exists_good_of_outdegree_le_four r hr
      ⟨a, (Finset.card_le_card sub).trans (by omega)⟩
    exact (bad v).not_ge hv
  obtain ⟨v, hv, hc⟩ := budget H ⟨a, ha⟩ keep
  have hgap := bad v
  have hn := mt (memH v).mpr hv
  let k := (firstNeighbors r v).card - (secondNeighbors r v).card
  have hk : 2 ≤ k := by dsimp [k]; omega
  have he : (firstNeighbors r v).card = (secondNeighbors r v).card + k := by
    dsimp [k]; omega
  obtain ⟨hsize, heq⟩ := dominating_cut r hr H dom v k (by omega)
  refine ⟨by omega, fun hfour => ?_⟩
  obtain ⟨p, hp, hpv, hS, hT⟩ := heq (by omega)
  exact ⟨v, hv, p, hp, hpv, by omega, hS, hT⟩

end VertexDeletion
```
