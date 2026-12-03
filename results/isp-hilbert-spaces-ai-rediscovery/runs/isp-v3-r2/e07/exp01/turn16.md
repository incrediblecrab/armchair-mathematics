```lean
open scoped BigOperators

-- For the ternary exhaustion, the magnitude of edge i is 2^(-g i).
-- Compute the cost of EVERY interval of length 3^m, not just aligned intervals.
theorem ternary_cut_window_cost
    (g : ℕ → ℕ)
    (h0 : ∀ q, g (3 * q) = 1)
    (h1 : ∀ q, g (3 * q + 1) = 1)
    (h2 : ∀ q, g (3 * q + 2) = 3 * g q)
    (m n : ℕ) :
    3 * (∑ i ∈ Finset.range (3 ^ m), g (n + i)) =
      3 ^ m * (2 * m + 3 * g (n / 3 ^ m)) := by
  have digit (q r : ℕ) (hr : r < 3) :
      g (3*q+r) + g (3*q+r+1) + g (3*q+r+2) = 2 + 3*g q := by
    interval_cases r
    · simp only [Nat.add_zero, h0, h1, h2]
    · rw [show 3*q+1+1 = 3*q+2 by omega,
          show 3*q+1+2 = 3*(q+1) by omega, h1, h2, h0]
      omega
    · rw [show 3*q+2+1 = 3*(q+1) by omega,
          show 3*q+2+2 = 3*(q+1)+1 by omega, h2, h0, h1]
      omega
  have triple (a : ℕ) : g a + g (a+1) + g (a+2) = 2 + 3*g (a/3) := by
    have hh := digit (a/3) (a%3) (Nat.mod_lt _ (by decide))
    rwa [show 3*(a/3)+a%3 = a by omega] at hh
  let S (a k : ℕ) := ∑ i ∈ Finset.range k, g (a+i)
  have step (a k : ℕ) : S a (k+1) = S a k + g (a+k) :=
    Finset.sum_range_succ _ _
  have block (a L : ℕ) : S a (3*L) = 2*L + 3*S (a/3) L := by
    induction L with
    | zero => simp [S]
    | succ L ih =>
      rw [show 3*(L+1) = (3*L+2)+1 by omega, step a (3*L+2),
        step a (3*L+1), step a (3*L), ih, step (a/3) L]
      have ht := triple (a+3*L)
      rw [show (a+3*L)/3 = a/3+L by omega] at ht
      simp only [← Nat.add_assoc]
      omega
  change 3 * S n (3^m) = _
  induction m generalizing n with
  | zero => simp [S]
  | succ m ih =>
    have he := ih (n/3)
    rw [Nat.div_div_eq_div_mul] at he
    calc
      3 * S n (3^(m+1)) = 3 * (2*3^m + 3*S (n/3) (3^m)) := by
        rw [pow_succ', block]
      _ = 6*3^m + 3*(3*S (n/3) (3^m)) := by ring
      _ = _ := by rw [he, pow_succ']; ring
```
