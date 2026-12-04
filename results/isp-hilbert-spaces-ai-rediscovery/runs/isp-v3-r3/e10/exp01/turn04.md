```lean
theorem jordan_periodic_flag_discrepancy
    (d L : ℕ) (hd : 0 < d) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    |(∑ j ∈ Finset.range L, w (j % d)) -
      (L : ℝ) / d * (∑ j ∈ Finset.range d, w (j % d))| ≤
      ∑ j ∈ Finset.range d, w (j % d) := by
  let F (k : ℕ) := ∑ j ∈ Finset.range k, w (j % d)
  change |F L - (L : ℝ) / d * F d| ≤ F d
  have hF : Monotone F := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun k _ _ => hw _)
  have hn : 0 ≤ F d := Finset.sum_nonneg (fun _ _ => hw _)
  have block (k : ℕ) : F (k * d) = (k : ℝ) * F d := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      calc
        F ((k + 1) * d) = F (k * d) + F d := by
          simp [F, Nat.succ_mul, Finset.sum_range_add, Nat.add_mod]
        _ = ((k + 1 : ℕ) : ℝ) * F d := by rw [ih]; push_cast; ring
  let q := L / d
  have decomp : L = L % d + q * d := by
    simpa [q, Nat.mul_comm] using (Nat.mod_add_div L d).symm
  have hrem := Nat.mod_lt L hd
  have h₁ : q * d ≤ L := by omega
  have h₂ : L ≤ (q + 1) * d := by rw [Nat.add_mul, one_mul]; omega
  have lo := hF h₁
  have hi := hF h₂
  rw [block] at lo hi
  push_cast at hi
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have lo' : (q : ℝ) ≤ (L : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast h₁)
  have hi' : (L : ℝ) / d ≤ (q : ℝ) + 1 :=
    (div_le_iff₀ hd').mpr (by exact_mod_cast h₂)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right lo' hn,
    mul_le_mul_of_nonneg_right hi' hn]
```
