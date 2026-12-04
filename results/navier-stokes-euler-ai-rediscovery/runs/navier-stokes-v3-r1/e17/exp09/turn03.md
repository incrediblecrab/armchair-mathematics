```lean
open MeasureTheory Set

private theorem annIntUnit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {b : X → ℝ} (hb : Measurable b)
    (hn : ∀ x, 0 ≤ b x) (hu : ∀ x, b x ≤ 1) : Integrable b μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hb.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hu x

private theorem annSqrtUnit {s : ℝ} (hn : 0 ≤ s) (hu : s ≤ 1) :
    Real.sqrt s ≤ 1 := by
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg s]

private theorem annSqrtMean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (b : X → ℝ) (hb : Measurable b)
    (hn : ∀ x, 0 ≤ b x) (hu : ∀ x, b x ≤ 1) :
    (∫ x, Real.sqrt (b x) ∂μ) ≤ Real.sqrt (μ.real univ * ∫ x, b x ∂μ) := by
  let M := μ.real univ
  let s := ∫ x, Real.sqrt (b x) ∂μ
  have hg (x : X) := annSqrtUnit (hn x) (hu x)
  have hi := annIntUnit μ hb hn hu
  have hgi := annIntUnit μ (Real.continuous_sqrt.measurable.comp hb)
    (fun x => Real.sqrt_nonneg (b x)) hg
  have hs : s ≤ M := calc
    _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := integral_mono hgi (integrable_const _) hg
    _ = _ := by simp [M, Measure.real]
  by_cases hM : 0 < M
  · have hj : Integrable (fun x => M^2 * b x - (2*M*s) * Real.sqrt (b x)) μ :=
      (hi.const_mul _).sub (hgi.const_mul _)
    have hv : 0 ≤ ∫ x, (M^2 * b x - (2*M*s) * Real.sqrt (b x)) + s^2 ∂μ := by
      apply integral_nonneg
      intro x
      calc
        0 ≤ (M * Real.sqrt (b x) - s)^2 := sq_nonneg _
        _ = _ := by
          linear_combination M^2 * Real.sq_sqrt (hn x)
    rw [integral_add hj (integrable_const _),
      integral_sub (hi.const_mul _) (hgi.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul] at hv
    change 0 ≤ M^2 * (∫ x, b x ∂μ) - (2*M*s)*s + M*s^2 at hv
    apply Real.le_sqrt_of_sq_le
    change s^2 ≤ M * ∫ x, b x ∂μ
    by_contra! h
    nlinarith only [mul_pos hM (sub_pos.mpr h), hv]
  · exact (hs.trans (le_of_not_gt hM)).trans (Real.sqrt_nonneg _)

theorem annular_sine_bound_of_bracket
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (b : X × Y → ℝ) (hb : Measurable b)
    (hn : ∀ q, 0 ≤ b q) (hu : ∀ q, b q ≤ 1) :
    (∫ x, ∫ y, Real.sqrt (b (x,y)) ∂η ∂μ) ≤
      Real.sqrt ((μ.real univ * η.real univ) * (∫ x, ∫ y, b (x,y) ∂η ∂μ)) := by
  have hi := annIntUnit (μ.prod η) hb hn hu
  have hgi := annIntUnit (μ.prod η) (Real.continuous_sqrt.measurable.comp hb)
    (fun q => Real.sqrt_nonneg (b q)) (fun q => annSqrtUnit (hn q) (hu q))
  have hmass : (μ.prod η).real univ = μ.real univ * η.real univ := by
    change ((μ.prod η) univ).toReal = (μ univ).toReal * (η univ).toReal
    rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  have h := annSqrtMean (μ.prod η) b hb hn hu
  rw [integral_prod _ hgi, integral_prod _ hi, hmass] at h
  exact h
```
