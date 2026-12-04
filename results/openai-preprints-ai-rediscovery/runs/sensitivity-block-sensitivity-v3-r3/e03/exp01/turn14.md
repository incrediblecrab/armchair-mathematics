```lean
namespace GuardPacking

theorem triangle_cost {J : Type} [DecidableEq J] (s : Finset J)
    (w : J → J → ℕ) (symm : ∀ i j, w i j = w j i)
    (tri : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      2 ≤ w i j + w i k + w j k) :
    s.card * s.card ≤ (∑ i ∈ s, ∑ j ∈ s, w i j) + 2 * s.card := by
  classical
  suffices aux : ∀ n : ℕ, ∀ t : Finset J, t ⊆ s → t.card = n →
      t.card * t.card ≤ (∑ i ∈ t, ∑ j ∈ t, w i j) + 2 * t.card by
    exact aux s.card s Finset.Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hts hn
    by_cases hz : ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ w i j = 0
    · obtain ⟨i, hi, j, hj, hij, hz⟩ := hz
      let r := (t.erase i).erase j
      have hir : i ∉ r := by simp [r]
      have hjr : j ∉ r := by simp [r]
      have hji : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have ht : insert i (insert j r) = t := by
        dsimp [r]
        rw [Finset.insert_erase hji, Finset.insert_erase hi]
      have hi' : i ∉ insert j r := by simp [hij, hir]
      have hc : t.card = r.card + 2 := by
        calc
          t.card = (insert i (insert j r)).card := congrArg Finset.card ht.symm
          _ = r.card + 2 := by
            rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjr]
      have sub : r ⊆ t := fun k hk =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      have small := ih r.card (by omega) r (fun k hk => hts (sub hk)) rfl
      have cross (k : J) (hk : k ∈ r) : 2 ≤ w i k + w j k := by
        have hik : i ≠ k := fun he => hir (he.symm ▸ hk)
        have hjk : j ≠ k := fun he => hjr (he.symm ▸ hk)
        simpa only [hz, Nat.zero_add] using
          tri i (hts hi) j (hts hj) k (hts (sub hk)) hij hik hjk
      have out : 2 * r.card ≤ (∑ k ∈ r, w i k) + ∑ k ∈ r, w j k := by
        simpa [Finset.sum_add_distrib, Nat.mul_comm] using Finset.sum_le_sum cross
      have back : 2 * r.card ≤ (∑ k ∈ r, w k i) + ∑ k ∈ r, w k j := by
        simpa only [← symm i, ← symm j] using out
      have split :
          (∑ a ∈ t, ∑ b ∈ t, w a b) =
            w i i + w i j + w j i + w j j +
            (∑ k ∈ r, w i k) + (∑ k ∈ r, w j k) +
            (∑ k ∈ r, w k i) + (∑ k ∈ r, w k j) +
            (∑ a ∈ r, ∑ b ∈ r, w a b) := by
        calc
          _ = ∑ a ∈ insert i (insert j r), ∑ b ∈ insert i (insert j r), w a b := by rw [ht]
          _ = _ := by
            simp only [Finset.sum_insert hi', Finset.sum_insert hjr, Finset.sum_add_distrib]
            omega
      rw [hc, split]
      have expand : (r.card + 2) * (r.card + 2) =
          r.card * r.card + 4 * r.card + 4 := by ring
      rw [expand]
      omega
    · have row (i : J) (hi : i ∈ t) : t.card ≤ (∑ j ∈ t, w i j) + 1 := by
        have hone (j : J) (hj : j ∈ t.erase i) : 1 ≤ w i j := by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
          by_contra! h
          exact hz ⟨i, hi, j, hmem, hne.symm, by omega⟩
        have lb := Finset.sum_le_sum hone
        simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at lb
        have h1 := Finset.sum_erase_add t (w i) hi
        have h2 := Finset.card_erase_add_one hi
        omega
      have hsum := Finset.sum_le_sum row
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
      omega

theorem thirteen_guard_cost (a : Fin 13 → Fin 13 → ℕ)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      2 ≤ (a i j + a j i) + (a i k + a k i) + (a j k + a k j)) :
    72 ≤ ∑ i, ∑ j, a i j := by
  have bound := triangle_cost Finset.univ (fun i j => a i j + a j i)
    (fun i j => Nat.add_comm _ _)
    (fun i _ j _ k _ => tri i j k)
  have swap : (∑ i : Fin 13, ∑ j : Fin 13, a j i) =
      ∑ i : Fin 13, ∑ j : Fin 13, a i j := Finset.sum_comm
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, swap] at bound
  omega

end GuardPacking
```
