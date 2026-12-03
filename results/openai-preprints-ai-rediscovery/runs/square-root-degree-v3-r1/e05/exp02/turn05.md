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
  have hc : (Finset.univ.filter (fun i : ι => i ∉ s)).card =
      Fintype.card ι - s.card := by
    rw [← Finset.card_compl]
    congr 1
    ext i
    simp
  calc
    _ = ∑ x : Cube ι, ∏ i, ((C (bitWeight s i (x i)) : ZP) *
          (if x i then X else 1)) := by
      simp only [wal, wt, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ b : Bool, ((C (bitWeight s i b) : ZP) *
          (if b then X else 1)) := by rw [Fintype.prod_sum]
    _ = _ := by
      simp only [one, Finset.prod_ite]
      simp [hc]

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
  | zero => cases k <;> simp [coeff_one]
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

theorem layer_cap (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (hb : ∀ x, synth a x = -8 ∨ synth a x = 8) (k : ℕ) :
    let n := Fintype.card ι;
    let v := ∑ d ∈ Finset.range 5, level a d * row d (n-d) k;
    -(8 * (n.choose k : ℤ)) ≤ v ∧ v ≤ 8 * (n.choose k : ℤ) := by
  classical
  dsimp only
  have h := congrArg (fun p : ZP => p.coeff k) (synth_gen a)
  simp only [finset_sum_coeff, coeff_C_mul, row_eq] at h
  rw [repack a hd (fun d => row d (Fintype.card ι-d) k)] at h
  have he := congrArg (fun p : ZP => p.coeff k) (wal_gen (∅ : Finset ι))
  simp [wal, bitWeight, finset_sum_coeff, row_zero] at he
  rw [← h, ← he]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro x hx <;>
    rcases hb x with h' | h' <;> rw [h'] <;> nlinarith [wt_nonneg x k]

def polarity (d : ℕ) : ℤ := if d = 2 ∨ d = 3 then -1 else 1

theorem rejection (a : Finset ι → ℤ) (hn : Fintype.card ι = 14)
    (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (h0 : level a 0 = 4) (h1 : level a 1 = 14) :
    ¬ (∀ x, synth a x = -8 ∨ synth a x = 8) := by
  intro hb
  have cost := ((eight_iff a).mp hb).2
  have pointwise (s : Finset ι) : a s * polarity s.card ≤ a s ^ 2 := by
    by_cases h : a s = 0
    · simp [h]
    · rcases lt_or_gt_of_ne h with hh | hh <;> unfold polarity <;> split <;>
        nlinarith [Int.le_sub_one_of_lt hh, sq_nonneg (a s)]
  have sumcost := le_trans (Finset.sum_le_sum (fun s _ => pointwise s)) cost
  rw [repack a hd polarity] at sumcost
  have b0 := (layer_cap a hd hb 0).2
  have b14 := (layer_cap a hd hb 14).2
  have b5 := (layer_cap a hd hb 5).2
  have b12 := (layer_cap a hd hb 12).1
  norm_num [hn, Finset.sum_range_succ, h0, h1, polarity, row, Nat.choose]
    at b0 b14 b5 b12 sumcost
  linarith only [b0, b14, b5, b12, sumcost]

end Biased14
```
