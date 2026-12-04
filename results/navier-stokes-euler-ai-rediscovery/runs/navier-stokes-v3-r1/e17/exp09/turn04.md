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
  have hgi : Integrable (fun x => Real.sqrt (b x)) μ :=
    annIntUnit μ (Real.continuous_sqrt.measurable.comp hb)
      (fun x => Real.sqrt_nonneg (b x)) hg
  have hs : s ≤ M := calc
    _ ≤ ∫ _ : X, (1 : ℝ) ∂μ := integral_mono hgi (integrable_const _) hg
    _ = _ := by simp [M, Measure.real]
  by_cases hM : 0 < M
  · have h₁ : Integrable (fun x => M^2 * b x) μ := hi.const_mul _
    have h₂ : Integrable (fun x => (2*M*s) * Real.sqrt (b x)) μ := hgi.const_mul _
    have hj : Integrable (fun x => M^2 * b x - (2*M*s) * Real.sqrt (b x)) μ :=
      h₁.sub h₂
    have hv : 0 ≤ ∫ x, (M^2 * b x - (2*M*s) * Real.sqrt (b x)) + s^2 ∂μ := by
      apply integral_nonneg
      intro x
      calc
        0 ≤ (M * Real.sqrt (b x) - s)^2 := sq_nonneg _
        _ = _ := by linear_combination M^2 * Real.sq_sqrt (hn x)
    rw [integral_add hj (integrable_const _), integral_sub h₁ h₂,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hv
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
  have hgi : Integrable (fun q => Real.sqrt (b q)) (μ.prod η) :=
    annIntUnit (μ.prod η) (Real.continuous_sqrt.measurable.comp hb)
      (fun q => Real.sqrt_nonneg (b q)) (fun q => annSqrtUnit (hn q) (hu q))
  have hmass : (μ.prod η).real univ = μ.real univ * η.real univ := by
    change ((μ.prod η) univ).toReal = (μ univ).toReal * (η univ).toReal
    rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  have h := annSqrtMean (μ.prod η) b hb hn hu
  rw [integral_prod _ hgi, integral_prod _ hi, hmass] at h
  exact h

theorem annular_coarse_mass_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (M₂ M₁ D : X → ℝ) (B : ℝ)
    (h₂ : Integrable M₂ μ) (h₂n : ∀ z, 0 ≤ M₂ z)
    (h₁n : ∀ z, 0 ≤ M₁ z) (h₁ : ∀ z, M₁ z ≤ B)
    (hD : ∀ z, D z ≤ M₂ z * M₁ z)
    (hm : AEStronglyMeasurable (fun z => Real.sqrt (M₂ z * M₁ z * D z)) μ) :
    (∫ z, Real.sqrt (M₂ z * M₁ z * D z) ∂μ) ≤ B * ∫ z, M₂ z ∂μ := by
  have hmaj (z : X) : Real.sqrt (M₂ z * M₁ z * D z) ≤ B * M₂ z := calc
    _ ≤ Real.sqrt ((M₂ z * M₁ z)^2) := Real.sqrt_le_sqrt (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hD z) (mul_nonneg (h₂n z) (h₁n z)))
    _ = M₂ z * M₁ z := Real.sqrt_sq (mul_nonneg (h₂n z) (h₁n z))
    _ ≤ M₂ z * B := mul_le_mul_of_nonneg_left (h₁ z) (h₂n z)
    _ = _ := mul_comm _ _
  have hi : Integrable (fun z => Real.sqrt (M₂ z * M₁ z * D z)) μ :=
    (h₂.const_mul B).mono' hm (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hmaj z)
  exact (integral_mono hi (h₂.const_mul B) hmaj).trans_eq (integral_const_mul _ _)
```
