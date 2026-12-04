```lean
/-- Fix an exterior configuration `o` and let `F o` be its possible blocker
sets. A book `J o i` is certified if every subset of it is a possible state.
The books may depend on the exterior. The left side counts *all* witnesses:
a small blocker set contained in several books is counted once per book.

Taking `2^M` near the mean fiber size bounds the fraction of configurations
captured by `m` books by twice `m` times the lower tail of `Binomial(M, 1/2)`.
In a graph link, the available part of any independent set is a certified book. -/
theorem adaptive_book_capture {Ω V : Type*} [DecidableEq V]
    (O : Finset Ω) (F : Ω → Finset (Finset V)) (m k M : ℕ)
    (J : Ω → Fin m → Finset V)
    (hJ : ∀ o ∈ O, ∀ i, (J o i).powerset ⊆ F o) :
    2 ^ M * (∑ o ∈ O, ∑ i : Fin m,
      ((F o).filter (fun B => B ⊆ J o i ∧ B.card ≤ k)).card) ≤
    m * (∑ j ∈ Finset.range (k + 1), M.choose j) *
      ∑ o ∈ O, max (2 ^ M) (F o).card := by
  classical
  let T (h : ℕ) := ∑ j ∈ Finset.range (k + 1), h.choose j
  have recT (h : ℕ) :
      T (h + 1) = T h + ∑ j ∈ Finset.range k, h.choose j := by
    dsimp only [T]
    rw [Finset.sum_range_succ' (fun j => (h + 1).choose j) k]
    simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
    have hs := Finset.sum_range_succ' (fun j => h.choose j) k
    simp only [Nat.choose_zero_right] at hs
    omega
  have monoT : Monotone T := monotone_nat_of_le_succ (fun h => by
    rw [recT h]
    omega)
  have doubleT (h : ℕ) : T (h + 1) ≤ 2 * T h := by
    have hs : (∑ j ∈ Finset.range k, h.choose j) ≤ T h := by
      dsimp only [T]
      rw [Finset.sum_range_succ]
      omega
    rw [recT h]
    omega
  have grow (b : ℕ) : T (M + b) ≤ 2 ^ b * T M := by
    induction b with
    | zero => simp
    | succ b ih =>
      calc
        _ ≤ 2 * T (M + b) := doubleT (M + b)
        _ ≤ 2 * (2 ^ b * T M) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
  let count (o : Ω) (i : Fin m) :=
    ((F o).filter (fun B => B ⊆ J o i ∧ B.card ≤ k)).card
  have one (o : Ω) (ho : o ∈ O) (i : Fin m) :
      2 ^ M * count o i ≤ T M * max (2 ^ M) (F o).card := by
    let s := J o i
    have hc : count o i ≤ T s.card := calc
      _ ≤ ((Finset.range (k + 1)).biUnion (fun j => s.powersetCard j)).card := by
        apply Finset.card_le_card
        intro B hB
        obtain ⟨_, hsub, hk⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
      _ ≤ ∑ j ∈ Finset.range (k + 1), (s.powersetCard j).card := by
        apply Finset.card_biUnion_le
      _ = _ := by simp [T, Finset.card_powersetCard]
    have hZ : 2 ^ s.card ≤ (F o).card := by
      simpa only [s, Finset.card_powerset] using Finset.card_le_card (hJ o ho i)
    by_cases h : s.card ≤ M
    · calc
        _ ≤ 2 ^ M * T M := Nat.mul_le_mul_left _ (hc.trans (monoT h))
        _ = T M * 2 ^ M := Nat.mul_comm _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
    · have he : M + (s.card - M) = s.card := by omega
      have hh := grow (s.card - M)
      rw [he] at hh
      calc
        _ ≤ 2 ^ M * (2 ^ (s.card - M) * T M) := Nat.mul_le_mul_left _ (hc.trans hh)
        _ = T M * 2 ^ s.card := by rw [← mul_assoc, ← pow_add, he, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (hZ.trans (le_max_right _ _))
  calc
    _ = ∑ o ∈ O, ∑ i : Fin m, 2 ^ M * count o i := by
      simp only [count, Finset.mul_sum]
    _ ≤ ∑ o ∈ O, ∑ _i : Fin m, T M * max (2 ^ M) (F o).card :=
      Finset.sum_le_sum (fun o ho => Finset.sum_le_sum (fun i _ => one o ho i))
    _ = m * T M * ∑ o ∈ O, max (2 ^ M) (F o).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      simp [nsmul_eq_mul, Nat.mul_assoc]
```
