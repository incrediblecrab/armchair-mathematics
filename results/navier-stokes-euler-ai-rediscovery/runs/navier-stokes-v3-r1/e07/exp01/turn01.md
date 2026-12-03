```lean
open scoped BigOperators

theorem low_shell_cubes {ι : Type*} (s : Finset ι) (λ b : ι → ℝ)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hλ : ∀ i ∈ s, λ i ≤ R)
    (henergy : ∑ i ∈ s, b i ^ 2 ≤ M ^ 2) :
    ∑ i ∈ s, (Real.sqrt (λ i) * b i) ^ 3 ≤ (Real.sqrt R * M) ^ 3 := by
  have hbM (i) (hi : i ∈ s) : b i ≤ M := by
    have h := Finset.single_le_sum (f := fun j => b j ^ 2)
      (fun j (_ : j ∈ s) => sq_nonneg (b j)) hi
    nlinarith [h.trans henergy, sq_nonneg (b i - M)]
  calc
    _ ≤ ∑ i ∈ s, (Real.sqrt R ^ 3 * M) * b i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg (λ i))
        (Real.sqrt_le_sqrt (hλ i hi)) 3
      have h₂ := mul_le_mul_of_nonneg_right (hbM i hi) (sq_nonneg (b i))
      rw [mul_pow]
      calc
        Real.sqrt (λ i) ^ 3 * b i ^ 3 ≤ Real.sqrt R ^ 3 * b i ^ 3 :=
          mul_le_mul_of_nonneg_right h₁ (pow_nonneg (hb i hi) 3)
        _ ≤ Real.sqrt R ^ 3 * (M * b i ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [h₂]) (by positivity)
        _ = _ := by ring
    _ = (Real.sqrt R ^ 3 * M) * ∑ i ∈ s, b i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt R ^ 3 * M) * M ^ 2 :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

theorem shell_three_mul_le_cubes {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : 3 * (a*b*c) ≤ a^3 + b^3 + c^3 := by
  have h := mul_nonneg (show 0 ≤ a+b+c by positivity)
    (show 0 ≤ (a-b)^2 + (b-c)^2 + (c-a)^2 by positivity)
  linarith only [show 0 ≤ 2*(a^3+b^3+c^3-3*(a*b*c)) by
    convert h using 1 <;> ring]
```
