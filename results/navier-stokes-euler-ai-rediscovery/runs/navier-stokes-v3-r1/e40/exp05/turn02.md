```lean
open MeasureTheory Set

namespace ResponseAudit

theorem schur_pair {k a b : ℝ} (hk : 0 ≤ k) :
    2 * (k * (a * b)) ≤ k * a^2 + k * b^2 := by
  nlinarith only [mul_nonneg hk (sq_nonneg (a - b))]

theorem poisson_duality_step {M J D κ : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hpair : M^2 ≤ J * D) (hschur : J ≤ κ * M) (hκ : 0 ≤ κ) :
    M ≤ κ * D := by
  rcases hM.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hκ hD
  · have hh := hpair.trans (mul_le_mul_of_nonneg_right hschur hD)
    nlinarith only [hh, mul_pos h (show 0 < M - κ * D from by
      by_contra! hle
      exact False.elim (by
        have : M ≤ κ * D := by linarith
        revert this
        tauto))]

end ResponseAudit

#check MeasureTheory.Integrable.swap
#check MeasureTheory.integrable_prod_iff
#check MeasureTheory.integrable_prod_iff'
#check MeasureTheory.integral_prod_swap
#check MeasureTheory.Integrable.mono'
#check MeasureTheory.Integrable.bdd_mul
#check MeasureTheory.Integrable.mono
#check MeasureTheory.Integrable.const_mul
#check MeasureTheory.Integrable.mul_const
#check MeasureTheory.integral_mono
#check MeasureTheory.integral_add
#check Measurable.stronglyMeasurable
#check MeasureTheory.StronglyMeasurable.integral_prod_right'
#check MeasureTheory.Integrable.integral_prod_left
#check MeasureTheory.integral_nonneg
```
