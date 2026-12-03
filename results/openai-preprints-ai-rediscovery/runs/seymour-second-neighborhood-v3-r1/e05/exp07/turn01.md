```lean
namespace DeletionFlow

def cut {V : Type} (r : V → V → Prop) (d a b : V) : Prop :=
  a ≠ d ∧ b ≠ d ∧ r a b

noncomputable def privateSet {V : Type} [Fintype V] (r : V → V → Prop) (d i : V) :
    Finset V := by
  classical
  exact (secondNeighbors r i).filter (fun j => j ≠ d ∧ j ∉ secondNeighbors (cut r d) i)

theorem private_iff {V : Type} [Fintype V] {r : V → V → Prop} {d i j : V}
    (hi : i ≠ d) :
    j ∈ privateSet r d i ↔ j ∈ secondNeighbors r i ∧ j ≠ d ∧
      ∀ a, r i a → r a j → a = d := by
  classical
  simp only [privateSet, Finset.mem_filter, secondNeighbors, Finset.mem_univ, true_and, cut]
  constructor
  · rintro ⟨⟨hji, hn, hpath⟩, hj, hcut⟩
    refine ⟨⟨hji, hn, hpath⟩, hj, fun a hia haj => ?_⟩
    by_contra ha
    exact hcut ⟨hji, fun h => hn h.2.2, a, ⟨hi, ha, hia⟩, ha, hj, haj⟩
  · rintro ⟨⟨hji, hn, hpath⟩, hj, hall⟩
    refine ⟨⟨hji, hn, hpath⟩, hj, ?_⟩
    rintro ⟨_, _, a, hia, haj⟩
    exact hia.2.1 (hall a hia.2.2 haj.2.2)

theorem cut_second_sub {V : Type} [Fintype V] (r : V → V → Prop) {d i j : V}
    (h : j ∈ secondNeighbors (cut r d) i) : j ∈ secondNeighbors r i := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, cut] at h ⊢
  obtain ⟨hji, hn, a, hia, haj⟩ := h
  exact ⟨hji, fun hij => hn ⟨hia.1, haj.2.1, hij⟩, a, hia.2.2, haj.2.2⟩

theorem entry {V : Type} [Fintype V] (r : V → V → Prop) {d i : V}
    (hi : i ≠ d) (j : V) :
    signedNeighbor r i j = signedNeighbor (cut r d) i j +
      (if j = d then signedNeighbor r i d else 0) -
      (if j ∈ privateSet r d i then 1 else 0) := by
  classical
  by_cases hj : j = d
  · subst j
    have hc : signedNeighbor (cut r d) i d = 0 := by
      simp [signedNeighbor, firstNeighbors, secondNeighbors, cut]
    simp [hc, privateSet]
  · have hf : j ∈ firstNeighbors (cut r d) i ↔ j ∈ firstNeighbors r i := by
      simp [firstNeighbors, cut, hi, hj]
    by_cases ht : j ∈ secondNeighbors (cut r d) i
    · have hs := cut_second_sub r ht
      simp [signedNeighbor, hf, hj, privateSet, hs, ht]
    · by_cases hs : j ∈ secondNeighbors r i <;>
        simp [signedNeighbor, hf, hj, privateSet, hs, ht]

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop)
    (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem row_identity {V : Type} [Fintype V] (r : V → V → Prop) {d i : V}
    (hi : i ≠ d) (w : V → ℚ) :
    gap r w i = gap (cut r d) w i + signedNeighbor r i d * w d -
      (privateSet r d i).sum w := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * w j =
      (signedNeighbor (cut r d) i j : ℚ) * w j +
      (if j = d then (signedNeighbor r i d : ℚ) * w j else 0) -
      (if j ∈ privateSet r d i then w j else 0) := by
    conv_lhs => rw [entry r hi j]
    push_cast
    split_ifs <;> push_cast <;> ring
  unfold gap
  simp_rw [he]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]

end DeletionFlow
```
