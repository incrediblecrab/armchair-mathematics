```lean
open scoped BigOperators

private abbrev VortSpace := EuclideanSpace ℝ (Fin 3)

def vortCrossSq (n m : VortSpace) : ℝ :=
  (n 1 * m 2 - n 2 * m 1)^2 +
  (n 2 * m 0 - n 0 * m 2)^2 +
  (n 0 * m 1 - n 1 * m 0)^2

theorem vort_tensor_identity (a b : ℝ) (n m : VortSpace)
    (hn : a * (∑ i, n i ^ 2) = a) (hm : b * (∑ i, m i ^ 2) = b) :
    (∑ i, ∑ j, (a * n i * n j - b * m i * m j)^2) - (a - b)^2 =
      2 * a * b * vortCrossSq n m := by
  calc
    _ = (a * (∑ i, n i ^ 2) - b * (∑ i, m i ^ 2))^2 +
          2 * a * b * vortCrossSq n m - (a - b)^2 := by
      simp [Fin.sum_univ_succ, vortCrossSq] <;> ring
    _ = _ := by rw [hn, hm]; ring

#check EuclideanSpace.real_norm_sq_eq
#check EuclideanSpace.norm_sq_eq
#check EuclideanSpace.norm_eq
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check MeasureTheory.integral_mul_le_Lp_mul_Lq
```
