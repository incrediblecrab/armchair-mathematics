```lean
namespace GuardPacking

-- w i j counts all guard incidences between two rows, in both directions.
-- If every triple costs at least two, a zero-cost pair costs at least
-- two against each remaining row. Removing that pair gives a sharp bound.
theorem triangle_cost {J : Type} [DecidableEq J] (s : Finset J)
    (w : J → J → ℕ) (symm : ∀ i j, w i j = w j i)
    (tri : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      2 ≤ w i j + w i k + w j k) :
    s.card * s.card ≤ (∑ i ∈ s, ∑ j ∈ s, w i j) + 2 * s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hz : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ w i j = 0
    · obtain ⟨i, hi, j, hj, hij, hz⟩ := hz
      let r := (s.erase i).erase j
      have hir : i ∉ r := by simp [r]
      have hjr : j ∉ r := by simp [r]
      have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hs : insert i (insert j r) = s := by
        dsimp [r]
        rw [Finset.insert_erase hji, Finset.insert_erase hi]
      have hi' : i ∉ insert j r := by simp [hij, hir]
      have hc : s.card = r.card + 2 := by
        rw [← hs, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjr]
      have sub : r ⊆ s := fun k hk =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      have rec := ih r.card (by omega) r
        (fun a ha b hb c hc => tri a (sub ha) b (sub hb) c (sub hc)) rfl
      have cross (k : J) (hk : k ∈ r) : 2 ≤ w i k + w j k := by
        have hik : i ≠ k := fun he => hir (he ▸ hk)
        have hjk : j ≠ k := fun he => hjr (he ▸ hk)
        simpa [hz] using tri i hi j hj k (sub hk) hij hik hjk
      have out : 2 * r.card ≤ (∑ k ∈ r, w i k) + ∑ k ∈ r, w j k := by
        simpa [Finset.sum_add_distrib, Nat.mul_comm] using Finset.sum_le_sum cross
      have back : 2 * r.card ≤ (∑ k ∈ r, w k i) + ∑ k ∈ r, w k j := by
        simpa only [← symm i, ← symm j] using out
      have split :
          (∑ a ∈ s, ∑ b ∈ s, w a b) =
            w i i + w i j + w j i + w j j +
            (∑ k ∈ r, w i k) + (∑ k ∈ r, w j k) +
            (∑ k ∈ r, w k i) + (∑ k ∈ r, w k j) +
            (∑ a ∈ r, ∑ b ∈ r, w a b) := by
        conv_lhs => rw [← hs]
        simp only [Finset.sum_insert hi', Finset.sum_insert hjr, Finset.sum_add_distrib]
        omega
      rw [← hn, hc, split]
      nlinarith
    · have row (i : J) (hi : i ∈ s) : s.card ≤ (∑ j ∈ s, w i j) + 1 := by
        have hone (j : J) (hj : j ∈ s.erase i) : 1 ≤ w i j := by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
          by_contra! h
          exact hz ⟨i, hi, j, hmem, hne.symm, by omega⟩
        have lb := Finset.sum_le_sum hone
        simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at lb
        have h1 := Finset.sum_erase_add s (w i) hi
        have h2 := Finset.card_erase_add_one hi
        omega
      have hsum := Finset.sum_le_sum row
      simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
        Nat.mul_one] at hsum
      rw [← hn]
      omega

end GuardPacking
```
