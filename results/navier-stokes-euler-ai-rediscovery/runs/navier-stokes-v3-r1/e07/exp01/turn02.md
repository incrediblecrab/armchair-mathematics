```lean
open scoped BigOperators

theorem low_shell_cubes {ι : Type*} (s : Finset ι) (freq b : ι → ℝ)
    {R M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hfreq : ∀ i ∈ s, freq i ≤ R)
    (henergy : ∑ i ∈ s, b i ^ 2 ≤ M ^ 2) :
    ∑ i ∈ s, (Real.sqrt (freq i) * b i) ^ 3 ≤ (Real.sqrt R * M) ^ 3 := by
  have hbM (i) (hi : i ∈ s) : b i ≤ M := by
    have h := Finset.single_le_sum (f := fun j => b j ^ 2)
      (fun j (_ : j ∈ s) => sq_nonneg (b j)) hi
    exact (sq_le_sq₀ (hb i hi) hM).mp (h.trans henergy)
  calc
    _ ≤ ∑ i ∈ s, (Real.sqrt R ^ 3 * M) * b i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg (freq i))
        (Real.sqrt_le_sqrt (hfreq i hi)) 3
      have h₂ := mul_le_mul_of_nonneg_right (hbM i hi) (sq_nonneg (b i))
      rw [mul_pow]
      calc
        Real.sqrt (freq i) ^ 3 * b i ^ 3 ≤ Real.sqrt R ^ 3 * b i ^ 3 :=
          mul_le_mul_of_nonneg_right h₁ (pow_nonneg (hb i hi) 3)
        _ ≤ Real.sqrt R ^ 3 * (M * b i ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [h₂]) (by positivity)
        _ = _ := by ring
    _ = (Real.sqrt R ^ 3 * M) * ∑ i ∈ s, b i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt R ^ 3 * M) * M ^ 2 :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

theorem shell_cube_increment {V : Type*} [SeminormedAddCommGroup V] (w u : V) :
    ‖w + u‖ ^ 3 ≤ ‖w‖ ^ 3 + (3/2 : ℝ) * ‖u‖ * (‖w + u‖^2 + ‖w‖^2) := by
  have ht := norm_add_le w u
  have hq : 0 ≤ ‖w+u‖^2 + ‖w+u‖ * ‖w‖ + ‖w‖^2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (show ‖w+u‖ - ‖w‖ ≤ ‖u‖ by linarith) hq
  have h₂ := mul_nonneg (norm_nonneg u) (sq_nonneg (‖w+u‖ - ‖w‖))
  nlinarith only [h₁, h₂]

theorem weighted_shell_cubes {ι : Type*} (s : Finset ι) (a : ι → ℝ) (K : ι → ι → ℝ)
    (L : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ L) (hc : ∀ j ∈ s, ∑ i ∈ s, K i j ≤ L) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * (a i * a j ^ 2) ≤ L * ∑ i ∈ s, a i ^ 3 := by
  have one (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      3 * (a i * a j ^ 2) ≤ a i ^ 3 + 2 * a j ^ 3 := by
    nlinarith only [mul_nonneg (show 0 ≤ a i + 2 * a j by linarith [ha i hi, ha j hj])
      (sq_nonneg (a i - a j))]
  have row : ∑ i ∈ s, ∑ j ∈ s, K i j * a i ^ 3 ≤ L * ∑ i ∈ s, a i ^ 3 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (pow_nonneg (ha i hi) 3)
  have col : ∑ i ∈ s, ∑ j ∈ s, K i j * a j ^ 3 ≤ L * ∑ j ∈ s, a j ^ 3 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (pow_nonneg (ha j hj) 3)
  have h : 3 * (∑ i ∈ s, ∑ j ∈ s, K i j * (a i * a j ^ 2)) ≤
      (∑ i ∈ s, ∑ j ∈ s, K i j * a i ^ 3) + 2 * (∑ i ∈ s, ∑ j ∈ s, K i j * a j ^ 3) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [mul_le_mul_of_nonneg_left (one i hi j hj) (hK i hi j hj)]
  linarith only [row, col, h]
```
