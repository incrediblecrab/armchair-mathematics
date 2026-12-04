```lean
open MeasureTheory

namespace ResponseAudit

theorem schur_row_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (k : α × α → ℝ) (a : α → ℝ) (κ : ℝ)
    (hkm : Measurable k) (ham : Measurable a)
    (hk : ∀ p, 0 ≤ k p) (ha : ∀ x, 0 ≤ a x)
    (hs : ∀ x y, k (y,x) = k (x,y))
    (hrowI : ∀ x, Integrable (fun y => k (x,y)) μ)
    (hrow : ∀ x, (∫ y, k (x,y) ∂μ) ≤ κ)
    (hmass : Integrable (fun x => (a x)^2) μ) :
    Integrable (fun p : α × α => k p * (a p.1 * a p.2)) (μ.prod μ) ∧
    (∫ p : α × α, k p * (a p.1 * a p.2) ∂μ.prod μ) ≤ (∫ x, (a x)^2 ∂μ) * κ := by
  let L : α × α → ℝ := fun p => (a p.1)^2 * k p
  let J : α × α → ℝ := fun p => k p * (a p.1 * a p.2)
  have hLm : Measurable L := by dsimp [L]; fun_prop
  have hJm : Measurable J := by dsimp [J]; fun_prop
  have hLn (p : α × α) : 0 ≤ L p := mul_nonneg (sq_nonneg _) (hk p)
  have hJn (p : α × α) : 0 ≤ J p := mul_nonneg (hk p) (mul_nonneg (ha _) (ha _))
  have hrm : Measurable (fun x => ∫ y, k (x,y) ∂μ) :=
    hkm.stronglyMeasurable.integral_prod_right'.measurable
  have hrn (x : α) : 0 ≤ ∫ y, k (x,y) ∂μ := integral_nonneg fun y => hk (x,y)
  have hri : Integrable (fun x => (a x)^2 * (∫ y, k (x,y) ∂μ)) μ := by
    apply (hmass.mul_const κ).mono'
    · exact ((ham.pow_const 2).mul hrm).stronglyMeasurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hrn x))]
        exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have hinner (x : α) : (∫ y, ‖L (x,y)‖ ∂μ) = (a x)^2 * (∫ y, k (x,y) ∂μ) := by
    calc
      _ = ∫ y, L (x,y) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
        by rw [Real.norm_eq_abs, abs_of_nonneg (hLn (x,y))])
      _ = _ := integral_const_mul _ _
  have hLI : Integrable L (μ.prod μ) := by
    apply (integrable_prod_iff hLm.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun x => (hrowI x).const_mul ((a x)^2)), ?_⟩
    simpa only [hinner] using hri
  have hLb : (∫ p, L p ∂μ.prod μ) ≤ (∫ x, (a x)^2 ∂μ) * κ := calc
    _ = ∫ x, (a x)^2 * (∫ y, k (x,y) ∂μ) ∂μ := by
      rw [integral_prod L hLI]
      simp only [L, integral_const_mul]
    _ ≤ ∫ x, (a x)^2 * κ ∂μ := integral_mono hri (hmass.mul_const κ)
      (fun x => mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _))
    _ = _ := integral_mul_const _ _
  have hpt (p : α × α) : 2 * J p ≤ L p + L p.swap := by
    obtain ⟨x,y⟩ := p
    change 2 * (k (x,y) * (a x * a y)) ≤ (a x)^2 * k (x,y) + (a y)^2 * k (y,x)
    rw [hs x y]
    nlinarith only [mul_nonneg (hk (x,y)) (sq_nonneg (a x - a y))]
  have hJI : Integrable J (μ.prod μ) := by
    apply (hLI.add hLI.swap).mono' hJm.stronglyMeasurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖J p‖ ≤ L p + L p.swap
      rw [Real.norm_eq_abs, abs_of_nonneg (hJn p)]
      linarith only [hpt p, hJn p]
  refine ⟨hJI, ?_⟩
  have hh : (∫ p, 2 * J p ∂μ.prod μ) ≤ (∫ p, L p + L p.swap ∂μ.prod μ) :=
    integral_mono (hJI.const_mul 2) (hLI.add hLI.swap) hpt
  rw [integral_const_mul, integral_add hLI hLI.swap] at hh
  have heq : (∫ p, (L ∘ Prod.swap) p ∂μ.prod μ) = ∫ p, L p ∂μ.prod μ :=
    integral_prod_swap L
  rw [heq] at hh
  change (∫ p, J p ∂μ.prod μ) ≤ _
  linarith only [hh, hLb]

theorem poisson_duality_step {M J D κ : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hpair : M^2 ≤ J * D) (hschur : J ≤ κ * M) (hκ : 0 ≤ κ) :
    M ≤ κ * D := by
  rcases hM.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hκ hD
  · by_contra! hbad
    have hh := hpair.trans (mul_le_mul_of_nonneg_right hschur hD)
    nlinarith only [hh, mul_pos h (sub_pos.mpr hbad)]

end ResponseAudit
```
