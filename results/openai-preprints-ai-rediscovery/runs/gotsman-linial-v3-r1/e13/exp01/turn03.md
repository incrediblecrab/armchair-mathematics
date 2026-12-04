```lean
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
  | zero => simpa using sq_nonneg (dyTreeWeight σ 0 - b)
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

theorem dyTreeWeightEnergy (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (i : ℕ) :
    (2 : ℝ)^i * (dyTreeWeight σ i)^2 = (2 : ℝ)^(i%2) := by
  have hp : (2 : ℝ)^i = ((2 : ℝ)^(i/2))^2 * (2 : ℝ)^(i%2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hp, dyTreeWeight]
  rcases hs i with ha | ha <;> rw [ha] <;> field_simp

-- For a subtree of m = 2^h leaves, multiplying both sums by m/2
-- gives the residual and raw sums of squared pair coefficients.
theorem dyTreeResidualFraction (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (h : ℕ) (hh : 3 ≤ h) :
    (∑ i ∈ Finset.range h, (2 : ℝ)^i * (dyTreeWeight σ i)^2) ≤
      24 * ∑ i ∈ Finset.range h, (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  have hu : (∑ i ∈ Finset.range h, (2 : ℝ)^i * (dyTreeWeight σ i)^2) ≤
      ∑ _i ∈ Finset.range h, (2 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    rw [dyTreeWeightEnergy σ hs i]
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with hz | ho <;> norm_num [*]
  simp at hu
  linarith only [hu, dyTreeBlockLoss σ hs b h hh]
```
