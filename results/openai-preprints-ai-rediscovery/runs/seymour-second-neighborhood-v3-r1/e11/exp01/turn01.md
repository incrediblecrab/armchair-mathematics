```lean
namespace PairRepair

open InsertionRefit
attribute [local instance] Classical.propDecidable
variable {V : Type}

def repair (r : V → V → Prop) (I O : Finset V) : Option V → Option V → Prop
  | none, none => False
  | some i, none => i ∈ I
  | none, some j => j ∈ O
  | some i, some j => r i j

theorem oriented {r : V → V → Prop} {I O : Finset V}
    (hr : IsOriented r) (hd : Disjoint I O) : IsOriented (repair r I O) := by
  constructor
  · intro a
    cases a with
    | none => exact fun h => h
    | some i => exact hr.loopless i
  · intro a b hab hba
    cases a with
    | none =>
      cases b with
      | none => exact hab
      | some j => exact Finset.disjoint_left.mp hd hba hab
    | some i =>
      cases b with
      | none => exact Finset.disjoint_left.mp hd hab hba
      | some j => exact hr.asymmetric hab hba

def touches (r : V → V → Prop) (I : Finset V) (i : V) : Prop :=
  ∃ k, r i k ∧ k ∈ I

noncomputable def extra (r : V → V → Prop) (O : Finset V) (i : V) : Finset V :=
  O.filter fun j => ¬ reached r i j

theorem reach_old_old (r : V → V → Prop) (I O : Finset V) (i j : V) :
    reached (repair r I O) (some i) (some j) ↔ reached r i j ∨ i ∈ I ∧ j ∈ O := by
  constructor
  · rintro (h | ⟨k, hik, hkj⟩)
    · exact Or.inl (Or.inl h)
    · cases k with
      | none => exact Or.inr ⟨hik, hkj⟩
      | some k => exact Or.inl (Or.inr ⟨k, hik, hkj⟩)
  · rintro ((h | ⟨k, hik, hkj⟩) | ⟨hi, hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hik, hkj⟩
    · exact Or.inr ⟨none, hi, hj⟩

theorem reach_old_new (r : V → V → Prop) (I O : Finset V) (i : V) :
    reached (repair r I O) (some i) none ↔ i ∈ I ∨ touches r I i := by
  constructor
  · rintro (h | ⟨k, hik, hk⟩)
    · exact Or.inl h
    · cases k with
      | none => exact False.elim hk
      | some k => exact Or.inr ⟨k, hik, hk⟩
  · rintro (h | ⟨k, hik, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hik, hk⟩

theorem reach_new_old [Fintype V] (r : V → V → Prop) (I O : Finset V) (j : V) :
    reached (repair r I O) none (some j) ↔ j ∈ PrivateCut.cover r O := by
  classical
  simp only [PrivateCut.cover, Finset.mem_union, Finset.mem_biUnion,
    firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, hk, hkj⟩)
    · exact Or.inl h
    · cases k with
      | none => exact False.elim hk
      | some k => exact Or.inr ⟨k, hk, hkj⟩
  · rintro (h | ⟨k, hk, hkj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hk, hkj⟩

private theorem signed_reach {X : Type} [Fintype X] {s : X → X → Prop}
    (hs : IsOriented s) (a b : X) :
    signedNeighbor s a b = 2 * (if s a b then (1 : ℤ) else 0) -
      (if reached s a b then 1 else 0) := by
  by_cases h : s a b
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h] <;> norm_num
  · by_cases hp : ∃ k, s a k ∧ s k b
    · have hne : b ≠ a := by
        rintro rfl
        obtain ⟨k, hak, hka⟩ := hp
        exact hs.asymmetric hak hka
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h, hp, hne]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h, hp]

variable [Fintype V] {r : V → V → Prop} {I O : Finset V}

theorem old_old (hr : IsOriented r) (hd : Disjoint I O) (i j : V) :
    signedNeighbor (repair r I O) (some i) (some j) =
      if i ∈ I then signedNeighbor r i j - (if j ∈ extra r O i then 1 else 0)
      else signedNeighbor r i j := by
  simp only [signed_reach (oriented hr hd), signed_reach hr, reach_old_old, repair,
    extra, Finset.mem_filter]
  by_cases h : reached r i j <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ O <;>
    simp [h, hi, hj]

theorem old_new (hr : IsOriented r) (hd : Disjoint I O) (i : V) :
    signedNeighbor (repair r I O) (some i) none =
      if i ∈ I then 1 else if touches r I i then -1 else 0 := by
  simp only [signed_reach (oriented hr hd), reach_old_new, repair]
  by_cases hi : i ∈ I <;> by_cases ht : touches r I i <;> simp [hi, ht]

theorem new_old (hr : IsOriented r) (hd : Disjoint I O) (j : V) :
    signedNeighbor (repair r I O) none (some j) =
      2 * (if j ∈ O then (1 : ℤ) else 0) -
        (if j ∈ PrivateCut.cover r O then 1 else 0) := by
  simp only [signed_reach (oriented hr hd), reach_new_old, repair]

theorem new_new : signedNeighbor (repair r I O) none none = 0 := by
  simp [signedNeighbor, firstNeighbors, secondNeighbors, repair]

end PairRepair
```
