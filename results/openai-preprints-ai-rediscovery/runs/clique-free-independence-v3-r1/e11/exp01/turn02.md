```lean
theorem hyperplane_average_square {ι : Type*} (s : Finset ι)
    (p x y : ι → ℝ) (A : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hm : ∑ i ∈ s, p i = 1)
    (h : ∀ i ∈ s, x i ^ 2 ≤ A * (x i + y i)) :
    (∑ i ∈ s, p i * x i) ^ 2 ≤ A * ∑ i ∈ s, p i * (x i + y i) := by
  let μ := ∑ i ∈ s, p i * x i
  calc
    μ ^ 2 = 2 * μ * (∑ i ∈ s, p i * x i) - μ ^ 2 * (∑ i ∈ s, p i) := by
      rw [hm]
      change μ ^ 2 = 2 * μ * μ - μ ^ 2 * 1
      ring
    _ = ∑ i ∈ s, p i * (2 * μ * x i - μ ^ 2) := by
      rw [Finset.mul_sum s (fun i => p i * x i) (2 * μ),
          Finset.mul_sum s p (μ ^ 2), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ s, A * (p i * (x i + y i)) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ p i * (A * (x i + y i)) := by
          apply mul_le_mul_of_nonneg_left _ (hp i hi)
          nlinarith [h i hi, sq_nonneg (x i - μ)]
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

theorem hyperplane_count_bound {ι : Type*} (s : Finset ι)
    (p x y : ι → ℝ) (A N D q B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (h : ∀ i ∈ s, x i ^ 2 ≤ A * (x i + y i))
    (hA : 0 ≤ A) (hN : 0 < N) (hD : 0 ≤ D) (hq : 0 < q) (hB : 0 ≤ B)
    (hv : ∑ i ∈ s, p i * x i = N * q)
    (he : ∑ i ∈ s, p i * (x i + y i) ≤ N * q + N * D * q ^ 2 * B) :
    N / (q⁻¹ + D * B) ≤ A := by
  have H := hyperplane_average_square s p x y A hp hm h
  rw [hv] at H
  apply (div_le_iff₀ (by positivity : 0 < q⁻¹ + D * B)).2
  calc
    N = (N * q) ^ 2 / (N * q ^ 2) := by field_simp
    _ ≤ (A * (N * q + N * D * q ^ 2 * B)) / (N * q ^ 2) :=
      div_le_div_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_left he hA)) (by positivity)
    _ = A * (q⁻¹ + D * B) := by field_simp

#check Finset.mul_sum
#check SimpleGraph.IsIndepSet.card_le_indepNum
#check SimpleGraph.indepNum_compl
#check SimpleGraph.cliqueNum_compl
#check SimpleGraph.turanDensity
#check SimpleGraph.commonNeighbors
#check SimpleGraph.neighborFinset
#check SimpleGraph.not_isNClique_of_cliqueFree
#check SimpleGraph.isNClique_iff
#check Real.sqrt_div
#check Finset.sum_ite_irrel
```
