```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

theorem weight_sum_sq_le_support {ι : Type*} (F : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ F, w i) ^ 2 ≤
      ((F.filter (fun i => w i ≠ 0)).card : ℝ) * ∑ i ∈ F, w i ^ 2 := by
  classical
  let G := F.filter (fun i => w i ≠ 0)
  have restrict_sum (p : ℕ) (hp : p ≠ 0) :
      (∑ i ∈ G, w i ^ p) = ∑ i ∈ F, w i ^ p := by
    rw [show G = F.filter (fun i => w i ≠ 0) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [hi, hp]
  have h₁ : (∑ i ∈ G, w i) = ∑ i ∈ F, w i := by
    simpa using restrict_sum 1 one_ne_zero
  have h₂ := restrict_sum 2 (by decide)
  have cs : (∑ i ∈ G, (1 : ℝ) * w i) ^ 2 ≤
      (∑ _i ∈ G, (1 : ℝ) ^ 2) * ∑ i ∈ G, w i ^ 2 := by
    first
    | exact Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) w
    | exact?
  simpa [h₁, h₂] using cs
```
