```lean
namespace FixedRowCriterion

open _root_.Problem.Problem (signedNeighbor)

variable {V : Type} [Fintype V]

def cut (s : Finset V) (r : V → V → Prop) (i j : V) : Prop :=
  i ∈ s ∧ r i j

noncomputable def direct (s : Finset V) (r : V → V → Prop) (w : V) : Finset V := by
  classical
  exact s.filter (fun i => r i w)

noncomputable def reached (s : Finset V) (r : V → V → Prop) (w : V) : Finset V := by
  classical
  exact s.filter (fun i => r i w ∨ ∃ u ∈ s, r i u ∧ r u w)

theorem cut_residual (s : Finset V) (r : V → V → Prop) (hr : IsOriented r)
    (y : V → ℤ) (w : V) :
    (∑ i ∈ s, y i * signedNeighbor (cut s r) i w) =
      2 * (direct s r w).sum y - (reached s r w).sum y := by
  classical
  unfold direct reached
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hf : w ∈ firstNeighbors (cut s r) i ↔ r i w := by
    simp [firstNeighbors, cut, hi]
  have hs : w ∈ secondNeighbors (cut s r) i ↔
      ¬ r i w ∧ ∃ u ∈ s, r i u ∧ r u w := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, cut, hi]
    constructor
    · rintro ⟨_, hn, u, hiu, hu, huw⟩
      exact ⟨hn, u, hu, hiu, huw⟩
    · rintro ⟨hn, u, hu, hiu, huw⟩
      refine ⟨?_, hn, u, hiu, hu, huw⟩
      rintro rfl
      exact hr.asymmetric hiu huw
  by_cases ha : r i w <;> by_cases he : ∃ u ∈ s, r i u ∧ r u w <;>
    simp [signedNeighbor, hf, hs, ha, he] <;> ring

theorem residual_le_cut {s : Finset V} {r q : V → V → Prop}
    (hq : ∀ i ∈ s, ∀ j, q i j ↔ r i j) (y : V → ℤ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (w : V) :
    (∑ i ∈ s, y i * signedNeighbor q i w) ≤
      ∑ i ∈ s, y i * signedNeighbor (cut s r) i w := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hy i hi)
  have hf : w ∈ firstNeighbors q i ↔ w ∈ firstNeighbors (cut s r) i := by
    simpa [firstNeighbors, cut, hi] using hq i hi w
  have hs : w ∈ secondNeighbors (cut s r) i → w ∈ secondNeighbors q i := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, cut, hi]
    rintro ⟨hne, hn, u, hiu, hu, huw⟩
    exact ⟨hne, fun h => hn ((hq i hi w).mp h), u,
      (hq i hi u).mpr hiu, (hq u hu w).mpr huw⟩
  by_cases hc : w ∈ secondNeighbors (cut s r) i
  · simp [signedNeighbor, hf, hc, hs hc]
  · by_cases hq' : w ∈ secondNeighbors q i <;>
      simp [signedNeighbor, hf, hc, hq'] <;> omega

theorem all_completions_iff (s : Finset V) (r : V → V → Prop) (hr : IsOriented r)
    (y : V → ℤ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∀ q : V → V → Prop, IsOriented q → (∀ i ∈ s, ∀ j, q i j ↔ r i j) →
      ∀ w, (∑ i ∈ s, y i * signedNeighbor q i w) ≤ 0) ↔
    ∀ w, 2 * (direct s r w).sum y ≤ (reached s r w).sum y := by
  constructor
  · intro h w
    have ho : IsOriented (cut s r) :=
      ⟨fun i a => hr.loopless i a.2, fun {_ _} a b => hr.asymmetric a.2 b.2⟩
    have hc := h (cut s r) ho (fun i hi j => by simp [cut, hi]) w
    rwa [cut_residual s r hr y w, sub_nonpos] at hc
  · intro h q _ hq w
    apply (residual_le_cut hq y hy w).trans
    rw [cut_residual, sub_nonpos]
    exacts [h w, hr]

end FixedRowCriterion
```
