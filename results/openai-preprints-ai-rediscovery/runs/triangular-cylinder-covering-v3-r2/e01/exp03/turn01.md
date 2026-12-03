```lean
theorem fiberMass_tangent (f a : ℝ) (hf : 0 ≤ f) (ha : 0 ≤ a) :
    3 * f - 2 * f * Real.sqrt f ≤ 3 * (1 - a) * f + a ^ 3 := by
  set x := Real.sqrt f
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = f := Real.sq_sqrt hf
  rw [← hx2]
  nlinarith only [mul_nonneg (sq_nonneg (x - a)) (show 0 ≤ 2 * x + a by linarith)]

theorem fiberMass_directionalBudget {m : ℕ} (f w : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hvol : 1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i))) (t : ℝ) :
    1 ≤ t * (∑ i, w i * f i) + ∑ i, (max 0 (1 - t * w i / 3)) ^ 3 := by
  calc
    1 ≤ _ := hvol
    _ ≤ ∑ i, (t * (w i * f i) + (max 0 (1 - t * w i / 3)) ^ 3) := by
      apply Finset.sum_le_sum
      intro i _
      let a := max 0 (1 - t * w i / 3)
      have ha : 0 ≤ a := le_max_left _ _
      have ha' : 1 - t * w i / 3 ≤ a := le_max_right _ _
      have hcoef : 3 * (1 - a) ≤ t * w i := by linarith
      have h := mul_le_mul_of_nonneg_right hcoef (hf i)
      change _ ≤ t * (w i * f i) + a ^ 3
      linarith [fiberMass_tangent (f i) a (hf i) ha]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
```
