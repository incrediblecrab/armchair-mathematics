```lean
-- Level i is zero-based, so its number of leaf pairs is (m/2) * 2^i.
-- Subtracting b allows the part predictable from the block sum to be removed.
noncomputable def dyTreeWeight (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  σ i / (2 : ℝ)^(i/2)

theorem dyTreePairLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (k : ℕ) :
    (1/3 : ℝ) ≤ (2 : ℝ)^(2*k+1) * (dyTreeWeight σ (2*k+1) - b)^2 +
      (2 : ℝ)^(2*k+2) * (dyTreeWeight σ (2*k+2) - b)^2 := by
  let t : ℝ := 2^k
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hp : (2 : ℝ)^(2*k) = t^2 := by
    rw [Nat.mul_comm 2 k, pow_mul]
  have he : (2 : ℝ)^(2*k+1) * (dyTreeWeight σ (2*k+1) - b)^2 +
      (2 : ℝ)^(2*k+2) * (dyTreeWeight σ (2*k+2) - b)^2 =
      2 * (σ (2*k+1) - b*t)^2 + (σ (2*k+2) - 2*b*t)^2 := by
    simp only [dyTreeWeight, show (2*k+1)/2 = k by omega,
      show (2*k+2)/2 = k+1 by omega, pow_add, hp]
    change t^2 * 2^1 * (σ (2*k+1)/t - b)^2 +
      t^2 * 2^2 * (σ (2*k+2)/(t*2^1) - b)^2 = _
    field_simp
    <;> ring
  rw [he]
  have hv := sq_nonneg (σ (2*k+1) + σ (2*k+2) - 3*b*t)
  rcases hs (2*k+1) with ha | ha <;> rcases hs (2*k+2) with hc | hc <;>
    rw [ha, hc] at hv ⊢ <;> nlinarith only [hv]

theorem dyTreePrefixLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (k : ℕ) :
    (k : ℝ)/3 ≤ ∑ i ∈ Finset.range (2*k+1),
      (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, dyTreePairLoss σ hs b k]

theorem dyTreeBlockLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (h : ℕ) (hh : 3 ≤ h) :
    (h : ℝ)/12 ≤ ∑ i ∈ Finset.range h,
      (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  let k := (h-1)/2
  have hk : 2*k+1 ≤ h := by dsimp [k]; omega
  have hk' : h ≤ 4*k := by dsimp [k]; omega
  have hkR : (h : ℝ) ≤ 4*(k : ℝ) := by exact_mod_cast hk'
  calc
    (h : ℝ)/12 ≤ (k : ℝ)/3 := by linarith
    _ ≤ _ := dyTreePrefixLoss σ hs b k
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun _ _ _ => by positivity)
```
