```lean
namespace CloneReservation

def gap {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, M i j * x j

noncomputable def active {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => x j % 2 = 1 ∧ M i j ≠ 0)

private theorem mask_sum {V : Type} [Fintype V] (S : Finset V) [DecidablePred (· ∈ S)] :
    (∑ j : V, if j ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [← Finset.sum_filter]
  simp

theorem compatible_signing {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (R : V → Finset V) (sub : ∀ i, R i ⊆ active M x i)
    (compat : ∀ i k j, j ∈ R i → j ∈ R k → M i j = M k j)
    (demand : ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * (R i).card) :
    ∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i := by
  classical
  let pos (j : V) := ∃ k, j ∈ R k ∧ M k j = 1
  let s (j : V) : ℤ := if x j % 2 = 1 then (if pos j then 1 else -1) else 0
  refine ⟨s, fun j => ?_, fun j => ?_, fun i => ?_⟩
  · dsimp [s]
    split_ifs <;> decide
  · dsimp [s]
    split_ifs <;> omega
  · have one (j : V) (hj : j ∈ R i) : M i j * s j = 1 := by
      obtain ⟨ho, hn⟩ : x j % 2 = 1 ∧ M i j ≠ 0 := by
        simpa [active] using sub i hj
      rcases unit i j with h | h | h
      · have no : ¬ pos j := by
          rintro ⟨k, hk, hp⟩
          have := compat i k j hj hk
          omega
        simp [s, ho, no, h]
      · exact (hn h).elim
      · have yes : pos j := ⟨i, hj, h⟩
        simp [s, ho, yes, h]
    have point (j : V) :
        2 * (if j ∈ R i then (1 : ℤ) else 0) -
          (if j ∈ active M x i then 1 else 0) ≤ M i j * s j := by
      by_cases hj : j ∈ R i
      · simp [hj, sub i hj, one j hj]
      · by_cases ho : x j % 2 = 1
        · rcases unit i j with h | h | h <;> by_cases hp : pos j <;>
            simp [hj, active, ho, h, s, hp]
        · simp [hj, active, ho, s]
    have all := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => point j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mask_sum, mask_sum] at all
    change 2 - gap M x i ≤ ∑ j, M i j * s j
    linarith [demand i]

#check Finset.all_card_le_biUnion_card_iff_existsInjective

end CloneReservation
```
