```lean
open scoped BigOperators

def tag_word_operator {R : Type*} [Monoid R] (A : ℕ → R) (k : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => tag_word_operator A k n * (A n) ^ (k n)

theorem tag_carry_replacement {R : Type*} [NormedRing R] [NormOneClass R]
    (X N : ℕ → R) (ε : ℕ → ℝ)
    (hX : ∀ j, ‖X j‖ ≤ 1) (hN : ∀ j, ‖N j‖ ≤ 1)
    (hε : ∀ j, ‖X j - N j‖ ≤ ε j)
    (k : ℕ → ℕ) (hk : ∀ j, k j ≤ 2) (s : ℕ) :
    ‖tag_word_operator X k s - tag_word_operator N k s‖ ≤
      2 * ∑ j ∈ Finset.range s, ε j := by
  have cmul (a b : R) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using
      mul_le_mul ha hb (norm_nonneg b) (zero_le_one : (0 : ℝ) ≤ 1))
  have cpow (a : R) (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a^n‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact cmul _ _ ih ha
  have step (a b c d : R) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖a*c - b*d‖ ≤ ‖a-b‖ + ‖c-d‖ := by
    calc
      _ = ‖(a-b)*d + a*(c-d)‖ := by congr 1 <;> noncomm_ring
      _ ≤ ‖(a-b)*d‖ + ‖a*(c-d)‖ := norm_add_le _ _
      _ ≤ ‖a-b‖*‖d‖ + ‖a‖*‖c-d‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖a-b‖*1 + 1*‖c-d‖ := add_le_add
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      _ = _ := by ring
  have hp (j n : ℕ) : ‖(X j)^n - (N j)^n‖ ≤ (n : ℝ)*ε j := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = ‖(X j)^n * X j - (N j)^n * N j‖ := by simp only [pow_succ]
        _ ≤ ‖(X j)^n - (N j)^n‖ + ‖X j - N j‖ :=
          step _ _ _ _ (cpow _ (hX j) _) (hN j)
        _ ≤ (n : ℝ)*ε j + ε j := add_le_add ih (hε j)
        _ = _ := by push_cast <;> ring
  have hw (n : ℕ) : ‖tag_word_operator X k n‖ ≤ 1 := by
    induction n with
    | zero => simp [tag_word_operator]
    | succ n ih => exact cmul _ _ ih (cpow _ (hX n) _)
  induction s with
  | zero => simp [tag_word_operator]
  | succ n ih =>
    calc
      _ ≤ ‖tag_word_operator X k n - tag_word_operator N k n‖ +
          ‖(X n)^(k n) - (N n)^(k n)‖ :=
        step _ _ _ _ (hw n) (cpow _ (hN n) _)
      _ ≤ 2 * (∑ j ∈ Finset.range n, ε j) + 2 * ε n := by
        apply add_le_add ih
        apply (hp n _).trans
        apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans (hε n))
        exact_mod_cast hk n
      _ = _ := by rw [Finset.sum_range_succ, mul_add]

theorem tag_carry_array_sq {R : Type*} [NormedRing R] [NormOneClass R]
    (X N : ℕ → R) (ε : ℕ → ℝ)
    (hX : ∀ j, ‖X j‖ ≤ 1) (hN : ∀ j, ‖N j‖ ≤ 1)
    (hε : ∀ j, ‖X j - N j‖ ≤ ε j)
    (s : ℕ) (k : Fin (3^s) → ℕ → ℕ) (hk : ∀ i j, k i j ≤ 2) :
    (∑ i, ‖tag_word_operator X (k i) s - tag_word_operator N (k i) s‖^2) ≤
      (3 : ℝ)^s * (2 * ∑ j ∈ Finset.range s, ε j)^2 := by
  calc
    _ ≤ ∑ _i : Fin (3^s), (2 * ∑ j ∈ Finset.range s, ε j)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (tag_carry_replacement X N ε hX hN hε (k i) (hk i) s) 2
    _ = _ := by simp [nsmul_eq_mul]
```
