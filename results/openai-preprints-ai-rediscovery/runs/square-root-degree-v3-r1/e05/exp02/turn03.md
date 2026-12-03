```lean
namespace Biased14

open QuarticSV Polynomial

abbrev ZP := Polynomial ℤ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wt (x : Cube ι) : ZP :=
  ∏ i, if x i then X else 1

theorem wt_nonneg (x : Cube ι) (k : ℕ) : 0 ≤ (wt x).coeff k := by
  classical
  simp [wt, Finset.prod_ite, coeff_X_pow] <;> split <;> decide

theorem wal_gen (s : Finset ι) :
    ∑ x : Cube ι, C (wal s x) * wt x =
      (1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card) := by
  classical
  have one (i : ι) : (∑ b : Bool, (C (bitWeight s i b) : ZP) *
      (if b then X else 1)) = if i ∈ s then 1-X else 1+X := by
    by_cases h : i ∈ s <;> simp [h, bitWeight] <;> ring
  calc
    _ = ∑ x : Cube ι, ∏ i, ((C (bitWeight s i (x i)) : ZP) *
          (if x i then X else 1)) := by
      simp only [wal, wt, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ b : Bool, ((C (bitWeight s i b) : ZP) *
          (if b then X else 1)) := by rw [Fintype.prod_sum]
    _ = _ := by
      simp only [one]
      simp [Finset.prod_ite, Finset.card_compl]

theorem synth_gen (a : Finset ι → ℤ) :
    ∑ x : Cube ι, C (synth a x) * wt x =
      ∑ s, C (a s) * ((1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card)) := by
  classical
  simp only [synth, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wal_gen]

def row : ℕ → ℕ → ℕ → ℤ
  | 0, n, k => n.choose k
  | m+1, n, 0 => row m n 0
  | m+1, n, k+1 => row m n (k+1) - row m n k

theorem row_zero (n k : ℕ) :
    ((1+X : ZP)^n).coeff k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    cases k <;> simp [ih, Nat.choose_succ_succ, add_comm]

theorem row_eq (m n k : ℕ) :
    ((1-X : ZP)^m * (1+X : ZP)^n).coeff k = row m n k := by
  induction m generalizing k with
  | zero => simp [row, row_zero]
  | succ m ih =>
    rw [pow_succ, mul_right_comm _ (1-X), mul_sub, mul_one]
    cases k <;> simp [ih, row]

def level (a : Finset ι → ℤ) (k : ℕ) : ℤ :=
  ∑ s, if s.card = k then a s else 0

theorem repack (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (w : ℕ → ℤ) : ∑ s, a s * w s.card = ∑ k ∈ Finset.range 5, level a k * w k := by
  classical
  simp only [level, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card < 5
  · simp [ite_mul, h]
  · have hs : a s = 0 := hd s (by omega)
    simp [hs]

end Biased14
```
