```lean
open scoped BigOperators

noncomputable def bdWeight (k : ℕ) (x : ℝ) : ℝ :=
  (1 - 1 / x ^ 2) ^ k / x ^ 2

theorem bd_row_majorant {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    (1 - 1 / u) ^ k / u ≤ 1 / (u + (k : ℝ)) := by
  have hp : 0 < u := by linarith
  have hb : 0 ≤ 1 - 1 / u := sub_nonneg.mpr ((div_le_one hp).2 hu)
  induction k with
  | zero => simp
  | succ k ih =>
    have hA : 0 < u + (k : ℝ) := by positivity
    have hB : 0 < u + ((k : ℝ) + 1) := by positivity
    calc
      (1 - 1 / u) ^ (k + 1) / u =
          ((1 - 1 / u) ^ k / u) * (1 - 1 / u) := by rw [pow_succ]; ring
      _ ≤ (1 / (u + (k : ℝ))) * (1 - 1 / u) :=
        mul_le_mul_of_nonneg_right ih hb
      _ = (u - 1) / ((u + (k : ℝ)) * u) := by
        field_simp [hp.ne', hA.ne'] <;> ring
      _ ≤ 1 / (u + ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]
        apply (div_le_div_iff₀ (mul_pos hA hp) hB).2
        nlinarith only [Nat.cast_nonneg (α := ℝ) k]

theorem bd_diagonal_bound (K N : ℕ) (hK : 0 < K) :
    (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range K,
      (bdWeight (K + j) ((n : ℝ) + 1)) ^ 2) ≤ 2 / Real.sqrt (K : ℝ) := by
  let t := Real.sqrt (K : ℝ)
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have ht : 0 < t := Real.sqrt_pos.2 hKr
  have ht2 : t ^ 2 = (K : ℝ) := Real.sq_sqrt hKr.le
  have hterm (n : ℕ) :
      (∑ j ∈ Finset.range K, (bdWeight (K + j) ((n : ℝ) + 1)) ^ 2) ≤
        2 / ((n : ℝ) + t) - 2 / ((n : ℝ) + 1 + t) := by
    let x := (n : ℝ) + 1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 1)]
    have hp : 0 < x ^ 2 := by linarith
    have hA : 0 < x ^ 2 + (K : ℝ) := by positivity
    have hb : 0 ≤ 1 - 1 / x ^ 2 := sub_nonneg.mpr ((div_le_one hp).2 hx2)
    have hrow (j : ℕ) : (bdWeight (K + j) x) ^ 2 ≤ (1 / (x ^ 2 + (K : ℝ))) ^ 2 := by
      unfold bdWeight
      apply pow_le_pow_left₀ (div_nonneg (pow_nonneg hb _) hp.le) _ 2
      apply (bd_row_majorant hx2 (K + j)).trans
      apply one_div_le_one_div_of_le hA
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have ha : 0 < (n : ℝ) + t := by positivity
    have hb' : 0 < (n : ℝ) + 1 + t := by positivity
    calc
      _ ≤ ∑ j ∈ Finset.range K, (1 / (x ^ 2 + (K : ℝ))) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hrow j)
      _ = (K : ℝ) * (1 / (x ^ 2 + (K : ℝ))) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (x ^ 2 + (K : ℝ)) * (1 / (x ^ 2 + (K : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)
      _ = 1 / (x ^ 2 + (K : ℝ)) := by field_simp [hA.ne']
      _ ≤ 2 / (((n : ℝ) + t) * ((n : ℝ) + 1 + t)) := by
        apply (div_le_div_iff₀ hA (mul_pos ha hb')).2
        dsimp only [x]
        nlinarith only [sq_nonneg ((n : ℝ) + 1 - t), ht2, hb'.le]
      _ = _ := by field_simp [ha.ne', hb'.ne'] <;> ring
  have hsum (M : ℕ) :
      (∑ n ∈ Finset.range M, ∑ j ∈ Finset.range K,
        (bdWeight (K + j) ((n : ℝ) + 1)) ^ 2) ≤
          2 / t - 2 / ((M : ℝ) + t) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, hterm M]
  exact (hsum N).trans (sub_le_self _ (by positivity))
```
