```lean
namespace HallPrivate

noncomputable def redundant {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) : Finset V := by
  classical
  exact (firstNeighbors r v).filter (fun x =>
    ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b)

theorem private_witness {V : Type} [Fintype V] {r : V → V → Prop} {v x : V}
    (hx : x ∈ firstNeighbors r v) (hn : x ∉ redundant r v) :
    ∃ b ∈ secondNeighbors r v, r x b ∧ ∀ a, r v a → r a b → a = x := by
  classical
  have hn' : ¬ ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b :=
    fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩)
  push Not at hn'
  obtain ⟨b, hb, huniq⟩ := hn'
  have hu (a : V) (hva : r v a) (hab : r a b) : a = x := by
    by_contra hne
    exact huniq a hne hva hab
  have ht : b ≠ v ∧ ¬ r v b ∧ ∃ a, r v a ∧ r a b := by
    simpa [secondNeighbors] using hb
  obtain ⟨a, hva, hab⟩ := ht.2.2
  exact ⟨b, hb, hu a hva hab ▸ hab, hu⟩

theorem partition_card {V : Type} [DecidableEq V] (A B : Finset V) :
    (A \ B).card + (A ∩ B).card = A.card := by
  have he : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hd : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  rw [← Finset.card_union_of_disjoint hd, he]

theorem private_capacity {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u \ firstNeighbors r v).card +
      ((firstNeighbors r v \ redundant r v).erase u).card ≤ (secondNeighbors r v).card := by
  classical
  let F := firstNeighbors r v
  let E := firstNeighbors r u
  let S := secondNeighbors r v
  let M := redundant r v
  let B := (F \ M).erase u
  have mf (a b : V) : b ∈ firstNeighbors r a ↔ r a b := by simp [firstNeighbors]
  have hb (x : V) (hx : x ∈ B) : x ≠ u ∧ x ∈ F ∧ x ∉ M := by
    obtain ⟨hu, hf⟩ := Finset.mem_erase.mp hx
    exact ⟨hu, Finset.mem_sdiff.mp hf⟩
  have hw (x : V) (hx : x ∈ B) :
      ∃ b ∈ S, r x b ∧ ∀ a, r v a → r a b → a = x :=
    private_witness (hb x hx).2.1 (hb x hx).2.2
  let g (x : V) : V := if hx : x ∈ B then (hw x hx).choose else x
  have hg (x : V) (hx : x ∈ B) :
      g x ∈ S ∧ r x (g x) ∧ ∀ a, r v a → r a (g x) → a = x := by
    simpa only [g, dif_pos hx] using (hw x hx).choose_spec
  have hB : B.card ≤ (S \ E).card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨(hg x hx).1, fun h => ?_⟩
      exact (hb x hx).1 ((hg x hx).2.2 u hvu ((mf u _).mp h)).symm
    · intro x hx y hy he
      apply (hg y hy).2.2 x ((mf v x).mp (hb x hx).2.1)
      rw [← he]
      exact (hg x hx).2.1
  have hA : E \ F ⊆ S ∩ E := by
    intro x hx
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_inter.mpr ⟨?_, he⟩
    change x ∈ secondNeighbors r v
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    have hux := (mf u x).mp he
    exact ⟨fun e => hr.asymmetric hvu (e ▸ hux), fun h => hn ((mf v x).mpr h), u, hvu, hux⟩
  have h₁ := Finset.card_le_card hA
  have h₂ := partition_card S E
  change (E \ F).card + B.card ≤ S.card
  omega

theorem internal_degree_bound {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u).card + ((firstNeighbors r v \ redundant r v).erase u).card ≤
      (secondNeighbors r v).card + (firstNeighbors r u ∩ firstNeighbors r v).card := by
  have h := private_capacity hr hvu
  have hp := partition_card (firstNeighbors r u) (firstNeighbors r v)
  omega

theorem common_redundant_bound {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u).card ≤ (secondNeighbors r v).card +
      (firstNeighbors r u ∩ redundant r v).card := by
  classical
  let E := firstNeighbors r u
  let F := firstNeighbors r v
  let M := redundant r v
  have h₁ : (E \ M) \ F ⊆ E \ F := by
    intro x hx
    obtain ⟨h, hf⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hf⟩
  have h₂ : (E \ M) ∩ F ⊆ (F \ M).erase u := by
    intro x hx
    obtain ⟨h, hf⟩ := Finset.mem_inter.mp hx
    obtain ⟨he, hm⟩ := Finset.mem_sdiff.mp h
    have hux : r u x := by simpa [E, firstNeighbors] using he
    exact Finset.mem_erase.mpr ⟨fun e => hr.loopless u (e ▸ hux), Finset.mem_sdiff.mpr ⟨hf, hm⟩⟩
  have h := private_capacity hr hvu
  change (E \ F).card + ((F \ M).erase u).card ≤ _ at h
  have h₃ := Finset.card_le_card h₁
  have h₄ := Finset.card_le_card h₂
  have h₅ := partition_card (E \ M) F
  have h₆ := partition_card E M
  change E.card ≤ _ + (E ∩ M).card
  omega

end HallPrivate
```
