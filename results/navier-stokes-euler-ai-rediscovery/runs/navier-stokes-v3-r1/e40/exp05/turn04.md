```lean
open MeasureTheory Set

namespace ResponseAudit

set_option maxHeartbeats 2400000 in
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
  let row : α → ℝ := fun x => ∫ y, k (x,y) ∂μ
  let L : α × α → ℝ := fun p => (a p.1)^2 * k p
  let Ls : α × α → ℝ := L ∘ Prod.swap
  let J : α × α → ℝ := fun p => k p * (a p.1 * a p.2)
  have hLm : Measurable L :=
    ((ham.comp measurable_fst).pow_const (2 : ℕ)).mul hkm
  have hJm : Measurable J :=
    hkm.mul ((ham.comp measurable_fst).mul (ham.comp measurable_snd))
  have hLn (p : α × α) : 0 ≤ L p := mul_nonneg (sq_nonneg _) (hk p)
  have hJn (p : α × α) : 0 ≤ J p := mul_nonneg (hk p) (mul_nonneg (ha _) (ha _))
  have hrm : Measurable row := hkm.stronglyMeasurable.integral_prod_right'.measurable
  have hrn (x : α) : 0 ≤ row x := integral_nonneg fun y => hk (x,y)
  have hri : Integrable (fun x => (a x)^2 * row x) μ := by
    refine (hmass.mul_const κ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((ham.pow_const (2 : ℕ)).mul hrm).stronglyMeasurable.aestronglyMeasurable
    · change ‖(a x)^2 * row x‖ ≤ (a x)^2 * κ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hrn x))]
      exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have hraw (x : α) : (∫ y, L (x,y) ∂μ) = (a x)^2 * row x :=
    integral_const_mul ((a x)^2) (fun y => k (x,y))
  have hinner (x : α) : (∫ y, ‖L (x,y)‖ ∂μ) = (a x)^2 * row x := calc
    _ = ∫ y, L (x,y) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hLn (x,y))))
    _ = _ := hraw x
  have hLI : Integrable L (μ.prod μ) := by
    apply (integrable_prod_iff hLm.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun x => (hrowI x).const_mul ((a x)^2)), ?_⟩
    rw [show (fun x => ∫ y, ‖L (x,y)‖ ∂μ) = (fun x => (a x)^2 * row x) from funext hinner]
    exact hri
  have hLsI : Integrable Ls (μ.prod μ) := hLI.swap
  have hswap : (∫ p, Ls p ∂μ.prod μ) = ∫ p, L p ∂μ.prod μ :=
    integral_prod_swap L
  have hLb : (∫ p, L p ∂μ.prod μ) ≤ (∫ x, (a x)^2 ∂μ) * κ := calc
    _ = ∫ x, (a x)^2 * row x ∂μ := by
      rw [integral_prod L hLI]
      exact integral_congr_ae (Filter.Eventually.of_forall hraw)
    _ ≤ ∫ x, (a x)^2 * κ ∂μ := integral_mono hri (hmass.mul_const κ)
      (fun x => mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _))
    _ = _ := integral_mul_const _ _
  have hpt (p : α × α) : 2 * J p ≤ L p + Ls p := by
    obtain ⟨x,y⟩ := p
    change 2 * (k (x,y) * (a x * a y)) ≤ (a x)^2 * k (x,y) + (a y)^2 * k (y,x)
    rw [hs x y]
    nlinarith only [mul_nonneg (hk (x,y)) (sq_nonneg (a x - a y))]
  have hJI : Integrable J (μ.prod μ) := by
    refine (hLI.add hLsI).mono' hJm.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖J p‖ ≤ L p + Ls p
    rw [Real.norm_eq_abs, abs_of_nonneg (hJn p)]
    linarith only [hpt p, hJn p]
  refine ⟨hJI, ?_⟩
  have hh : (∫ p, 2 * J p ∂μ.prod μ) ≤ ∫ p, L p + Ls p ∂μ.prod μ :=
    integral_mono (hJI.const_mul 2) (hLI.add hLsI) hpt
  rw [integral_const_mul, integral_add hLI hLsI, hswap] at hh
  change (∫ p, J p ∂μ.prod μ) ≤ _
  linarith only [hh, hLb]

theorem absorb_quarter {ν κ E dE Y q R : ℝ} (hν : 0 < ν) (hk : κ ≤ ν/4)
    (he : dE/2 + ν*Y^2 ≤ q*E + κ*Y^2 + R*Y) :
    dE + ν*Y^2 ≤ 2*q*E + 2*(R^2/ν) := by
  have hy : R * Y - ν/4 * Y^2 ≤ R^2/ν := (le_div_iff₀ hν).2 (by
    nlinarith only [sq_nonneg (ν*Y - 2*R)])
  nlinarith only [he, hy, mul_le_mul_of_nonneg_right hk (sq_nonneg Y)]

theorem enstrophy_absorb {ν η dD L a Y F : ℝ} (hν : 0 < ν) (hη : η ≤ ν/4)
    (he : dD/2 + ν*L^2 ≤ η*L^2 + (a*Y + F)*L) :
    dD + ν*L^2 ≤ (4/ν) * (a^2 * Y^2 + F^2) := by
  have h := absorb_quarter (E := 0) (q := 0) hν hη (by simpa using he)
  have hs : (a*Y + F)^2 / ν ≤ (2*a^2*Y^2 + 2*F^2) / ν :=
    div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (a*Y-F)]) hν.le
  calc
    _ ≤ 2*((a*Y+F)^2/ν) := by simpa using h
    _ ≤ 2*((2*a^2*Y^2 + 2*F^2)/ν) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

end ResponseAudit

#check exists_deriv_eq_slope
#check monotoneOn_of_deriv_nonneg
#check antitoneOn_of_deriv_nonpos
#check le_of_deriv_le
#check Convex.norm_image_sub_le_of_norm_deriv_le
#check ContinuousOn.exists_isMinOn
#check intervalIntegral.integral_const
#check intervalIntegral.integral_mono_on
```
