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
    firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨hv, fun hr => ?_⟩
    by_cases he : r u j
    · exact hn (Or.inl he)
    · exact hn (Or.inr ⟨hr, he⟩)
  · rintro ⟨hv, hn⟩
    refine ⟨hv, ?_⟩
    rintro (he | ⟨hr, _⟩)
    · exact hn (Or.inl he)
    · exact hn hr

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
      simp [insertArc, bit, ej, h.loopless, hs, hf]
  · subst j
    by_cases hs : reach r i v <;> by_cases hf : r i u <;>
      simp [insertArc, bit, ei, h.loopless, hs, hf]
  · simp [insertArc, bit, ei, ej]

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop)
    (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, (Problem.signedNeighbor r i j : ℚ) * x j

theorem insertion_gap {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v)
    (hvu : ¬ r v u) (x : V → ℚ) (i : V) :
    gap (insertArc r u v) x i - gap r x i =
      ((1 + (bit (v ∈ secondNeighbors r u) : ℚ)) * (bit (i = u) : ℚ) -
        (bit (i ∈ L r u v) : ℚ)) * x v -
        (bit (i = u) : ℚ) * ∑ j ∈ K r u v, x j := by
  classical
  let A : ℚ := (1 + (bit (v ∈ secondNeighbors r u) : ℚ)) * (bit (i = u) : ℚ) -
    (bit (i ∈ L r u v) : ℚ)
  change _ = A * x v - _
  have entry (j : V) :
      (Problem.signedNeighbor (insertArc r u v) i j : ℚ) -
          (Problem.signedNeighbor r i j : ℚ) =
        A * (bit (j = v) : ℚ) - (bit (i = u) : ℚ) * (bit (j ∈ K r u v) : ℚ) := by
    dsimp only [A]
    exact_mod_cast insertion_difference h hne huv hvu i j
  have indicator (p : Prop) [Decidable p] (z : ℚ) :
      (bit p : ℚ) * z = if p then z else 0 := by
    by_cases hp : p <;> simp [bit, hp]
  have ev : (∑ j, (bit (j = v) : ℚ) * x j) = x v := by
    simp [indicator]
  have es : (∑ j, (bit (j ∈ K r u v) : ℚ) * x j) = ∑ j ∈ K r u v, x j := by
    have hf : Finset.univ.filter (fun j => j ∈ K r u v) = K r u v := by
      ext j
      simp
    simp_rw [indicator]
    rw [← Finset.sum_filter, hf]
  unfold gap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, entry, sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ev, es]

end MaxArcInsertion
```
