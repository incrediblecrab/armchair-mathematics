```lean
namespace WidthBarrier

def level (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + K * level K n

theorem level_step (K n : ℕ) : level K (n+1) = level K n + K^n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    calc
      level K (n+1+1) = 1 + K * (level K n + K^n) := by rw [level, ih]
      _ = level K (n+1) + K^(n+1) := by rw [level, pow_succ]; ring

theorem level_mono (K : ℕ) : Monotone (level K) :=
  monotone_nat_of_le_succ fun n => by rw [level_step]; omega

theorem level_range (K n : ℕ) (hK : 2 ≤ K) :
    level K (n+1) + 1 ≤ 2 * K^n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    calc
      level K (n+1+1) + 1 = 1 + K * level K (n+1) + 1 := rfl
      _ ≤ K * (level K (n+1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ K * (2 * K^n) := Nat.mul_le_mul_left K ih
      _ = 2 * K^(n+1) := by rw [pow_succ]; ring

noncomputable def occupied {I J : Type} [Fintype J] (x : I × J → Bool)
    (i : I) : Finset J := Finset.univ.filter fun j => x (i,j) = true

noncomputable def value {I J : Type} [Fintype J] (K : ℕ)
    (x : I × J → Bool) (i : I) := level K (occupied x i).card

noncomputable def score {I J : Type} [Fintype I] [Fintype J] (K : ℕ)
    (x : I × J → Bool) := ∑ i, value K x i

theorem value_cap {I J : Type} [Fintype J] (K : ℕ) (x : I × J → Bool) (i : I) :
    value K x i ≤ level K (Fintype.card J) :=
  level_mono K (Finset.card_le_univ _)

theorem score_flip {I J : Type} [Fintype I] [Fintype J] (K : ℕ)
    (x : I × J → Bool) (i : I) (j : J) :
    score K x ≤ score K (flip x {(i,j)}) + value K x i ∧
    score K (flip x {(i,j)}) ≤ score K x + (1 + K * value K x i) := by
  classical
  let y := flip x {(i,j)}
  have outside (a : I) (ha : a ≠ i) : value K y a = value K x a := by
    have e : occupied y a = occupied x a := by
      ext z
      simp [occupied, y, flip, ha]
    simp [value, e]
  have sub : occupied y i ⊆ insert j (occupied x i) := by
    intro z hz
    by_cases h : z = j
    · simp [h]
    · simpa [occupied, y, flip, h] using hz
  have hc : (occupied y i).card ≤ (occupied x i).card + 1 :=
    (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hy : value K y i ≤ 1 + K * value K x i := level_mono K hc
  let rest := ∑ a ∈ (Finset.univ : Finset I).erase i, value K x a
  have splitx : rest + value K x i = score K x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have splity : rest + value K y i = score K y := by
    have er : rest = ∑ a ∈ (Finset.univ : Finset I).erase i, value K y a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (outside a (Finset.ne_of_mem_erase ha)).symm
    rw [er]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  change score K x ≤ score K y + value K x i ∧
    score K y ≤ score K x + (1 + K * value K x i)
  omega

noncomputable def planted {I J : Type} (i : I) (A : Finset J) (z : I × J) : Bool :=
  decide (z.1 = i ∧ z.2 ∈ A)

theorem planted_score {I J : Type} [Fintype I] [Fintype J]
    (K : ℕ) (i : I) (A : Finset J) :
    score K (planted i A) = level K A.card := by
  classical
  have hrow (a : I) : occupied (planted i A) a = if a = i then A else ∅ := by
    by_cases h : a = i <;> ext j <;> simp [h, occupied, planted]
  have hval (a : I) : value K (planted i A) a =
      if a = i then level K A.card else 0 := by
    by_cases h : a = i <;> simp [value, hrow, h, level]
  simp [score, hval]

end WidthBarrier
```
