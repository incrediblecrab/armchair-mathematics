```lean
namespace LocalStars

variable {I J : Type} [Fintype I] [Fintype J]
variable {f : (I → Bool) → Bool} {x : I → Bool} {B : J → Finset I}

structure Pack (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I) : Prop where
  sep : ∀ j k, j ≠ k → Disjoint (B j) (B k)
  changes : ∀ j, f (flip x (B j)) ≠ f x

def Least (f : (I → Bool) → Bool) (B : J → Finset I) : Prop :=
  ∀ (y : I → Bool) (D : J → Finset I), Pack f y D →
    (∑ j, (B j).card) ≤ ∑ j, (D j).card

theorem minimize (hw : Pack f x B) :
    ∃ (y : I → Bool) (D : J → Finset I), Pack f y D ∧ Least f D := by
  classical
  let Q : ℕ → Prop := fun t => ∃ (y : I → Bool) (D : J → Finset I),
    Pack f y D ∧ (∑ j, (D j).card) = t
  have hex : ∃ t, Q t := ⟨_, x, B, hw, rfl⟩
  obtain ⟨y, D, hd, hs⟩ := Nat.find_spec hex
  refine ⟨y, D, hd, ?_⟩
  intro z E he
  rw [hs]
  exact Nat.find_min' hex (show Q _ from ⟨z, E, he, rfl⟩)

noncomputable def hits (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem swapFlip (x : I → Bool) (A D : Finset I) :
    flip (flip x A) D = flip (flip x D) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hd : k ∈ D <;> simp [flip, ha, hd]

theorem rejoin (x : I → Bool) (A : Finset I) {i : I} (hi : i ∈ A) :
    flip (flip x {i}) (A.erase i) = flip x A := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, h]

theorem noErase (hw : Pack f x B) (hm : Least f B) {j : J} {i : I}
    (hi : i ∈ B j) (y : I → Bool)
    (here : f (flip y ((B j).erase i)) ≠ f y)
    (away : ∀ k, k ≠ j → f (flip y (B k)) ≠ f y) : False := by
  classical
  let D (k : J) := if k = j then (B k).erase i else B k
  have sub (k : J) : D k ⊆ B k := by
    by_cases h : k = j <;> simp [D, h, Finset.erase_subset]
  have hd : Pack f y D := by
    constructor
    · intro k l h
      exact (hw.sep k l h).mono (sub k) (sub l)
    · intro k
      by_cases h : k = j
      · subst k
        simpa [D] using here
      · simpa [D, h] using away k h
  have lt : (∑ k, (D k).card) < ∑ k, (B k).card := by
    apply Finset.sum_lt_sum (fun k _ => Finset.card_le_card (sub k))
    refine ⟨j, Finset.mem_univ _, ?_⟩
    simpa [D] using Finset.card_lt_card (Finset.erase_ssubset hi)
  exact (not_lt_of_ge (hm y D hd)) lt

theorem inside (hw : Pack f x B) (hm : Least f B) (j : J) :
    B j ⊆ hits f (flip x (B j)) := by
  classical
  intro i hi
  simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [CubeSAT.flip_erase x (B j) hi]
  intro h
  exact noErase hw hm hi x (by rw [h]; exact hw.changes j) (fun k _ => hw.changes k)

-- Lift the endpoint stars jointly with the star at the base. In a
-- minimum-total-size witness, every nonsensitive base direction in a
-- block needs an exterior disagreement at some other endpoint.
theorem covering (hw : Pack f x B) (hm : Least f B) {j : J} {i : I}
    (hi : i ∈ B j) :
    i ∈ hits f x ∨ ∃ k, i ∈ hits f (flip x (B k)) \ B k := by
  classical
  by_cases h : i ∈ hits f x
  · exact Or.inl h
  right
  by_contra hn
  have hbase : f (flip x {i}) = f x := by simpa [hits] using h
  apply noErase hw hm hi (flip x {i})
  · rw [rejoin _ _ hi, hbase]
    exact hw.changes j
  · intro k hk
    have hnotin : i ∉ B k := Finset.disjoint_left.mp (hw.sep j k hk.symm) hi
    have hn' : i ∉ hits f (flip x (B k)) :=
      fun hh => hn ⟨k, Finset.mem_sdiff.mpr ⟨hh, hnotin⟩⟩
    have hh : f (flip (flip x (B k)) {i}) = f (flip x (B k)) := by
      simpa [hits] using hn'
    rw [swapFlip x {i} (B k), hh, hbase]
    exact hw.changes k

end LocalStars
```
