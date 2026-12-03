```lean
namespace MaxArcInsertion

def reach {V : Type} (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def insertArc {V : Type} (r : V → V → Prop) (u v i j : V) : Prop :=
  r i j ∨ i = u ∧ j = v

noncomputable def K {V : Type} [Fintype V] (r : V → V → Prop) (u v : V) :
    Finset V := by
  classical
  exact firstNeighbors r v \ (firstNeighbors r u ∪ secondNeighbors r u)

noncomputable def L {V : Type} [Fintype V] (r : V → V → Prop) (u v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun i => r i u ∧ ¬ reach r i v)

noncomputable def bit (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

theorem mem_second_reach {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (i j : V) :
    j ∈ secondNeighbors r i ↔ reach r i j ∧ ¬ r i j := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, reach]
  constructor
  · rintro ⟨_, hn, hw⟩
    exact ⟨Or.inr hw, hn⟩
  · rintro ⟨hw, hn⟩
    obtain ⟨k, hik, hkj⟩ := hw.resolve_left hn
    exact ⟨fun e => h.asymmetric hik (e ▸ hkj), hn, k, hik, hkj⟩

theorem mem_K {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (u v j : V) :
    j ∈ K r u v ↔ r v j ∧ ¬ reach r u j := by
  classical
  simp only [K, Finset.mem_sdiff, Finset.mem_union, mem_second_reach h,
    firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, reach]
  tauto

theorem mem_L {V : Type} [Fintype V] (r : V → V → Prop) (u v i : V) :
    i ∈ L r u v ↔ r i u ∧ ¬ reach r i v := by
  classical
  simp [L]

theorem oriented_insert {V : Type} {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (hvu : ¬ r v u) :
    IsOriented (insertArc r u v) := by
  constructor
  · intro i
    rintro (he | ⟨hi, hj⟩)
    · exact h.loopless i he
    · exact hne (hi.symm.trans hj)
  · intro i j hij hji
    rcases hij with he | ⟨hi, hj⟩
    · rcases hji with hf | ⟨hj, hi⟩
      · exact h.asymmetric he hf
      · exact hvu (hi ▸ hj ▸ he)
    · rcases hji with hf | ⟨hj', _⟩
      · exact hvu (hi ▸ hj ▸ hf)
      · exact hne (hj'.symm.trans hj)

theorem reach_insert {V : Type} (r : V → V → Prop) (u v i j : V) :
    reach (insertArc r u v) i j ↔
      reach r i j ∨ (i = u ∧ (j = v ∨ r v j)) ∨ (r i u ∧ j = v) := by
  unfold reach insertArc
  constructor
  · rintro ((he | ⟨hi, hj⟩) | ⟨k, hik, hkj⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Or.inl ⟨hi, Or.inl hj⟩)
    · rcases hik with ha | ⟨hi, hk⟩ <;> rcases hkj with hb | ⟨hk', hj⟩
      · exact Or.inl (Or.inr ⟨k, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨hk' ▸ ha, hj⟩)
      · exact Or.inr (Or.inl ⟨hi, Or.inr (hk ▸ hb)⟩)
      · exact Or.inr (Or.inl ⟨hi, Or.inl hj⟩)
  · rintro ((he | ⟨k, ha, hb⟩) | ⟨hi, hj | hb⟩ | ⟨ha, hj⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inr ⟨k, Or.inl ha, Or.inl hb⟩
    · exact Or.inl (Or.inr ⟨hi, hj⟩)
    · exact Or.inr ⟨v, Or.inr ⟨hi, rfl⟩, Or.inl hb⟩
    · exact Or.inr ⟨u, Or.inl ha, Or.inr ⟨rfl, hj⟩⟩

theorem signed_eq_reach {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (i j : V) :
    Problem.signedNeighbor r i j = 2 * bit (r i j) - bit (reach r i j) := by
  classical
  have mf : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  simp only [Problem.signedNeighbor, mf, mem_second_reach h]
  by_cases he : r i j
  · have hs : reach r i j := Or.inl he
    simp [bit, he, hs]
  · by_cases hs : reach r i j <;> simp [bit, he, hs]

theorem insertion_difference {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v)
    (hvu : ¬ r v u) (i j : V) :
    Problem.signedNeighbor (insertArc r u v) i j - Problem.signedNeighbor r i j =
      ((1 + bit (v ∈ secondNeighbors r u)) * bit (i = u) - bit (i ∈ L r u v)) *
        bit (j = v) - bit (i = u) * bit (j ∈ K r u v) := by
  classical
  rw [signed_eq_reach (oriented_insert h hne hvu), signed_eq_reach h, reach_insert,
    mem_second_reach h, mem_L, mem_K h]
  by_cases ei : i = u <;> by_cases ej : j = v
  · subst i
    subst j
    by_cases hs : reach r u v <;> simp [insertArc, bit, huv, h.loopless, hs]
  · subst i
    by_cases hs : reach r u j <;> by_cases hf : r v j <;>
      simp [insertArc, bit, ej, h.loopless, hs, hf] <;> ring
  · subst j
    by_cases hs : reach r i v <;> by_cases hf : r i u <;>
      simp [insertArc, bit, ei, h.loopless, hs, hf] <;> ring
  · simp [insertArc, bit, ei, ej]

end MaxArcInsertion
```
