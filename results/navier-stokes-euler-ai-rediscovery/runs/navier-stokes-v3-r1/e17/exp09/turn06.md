```lean
open MeasureTheory Set

theorem annular_truncated_increment {r s c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : c ≤ 1) :
    (if 1 < r then r else 0)^2 * (if 1 < s then s else 0) * (1-c^2) ≤
      (if 1 < r then r else 0) * (r^2 + s^2 - 2*r*s*c) := by
  have hd : 0 ≤ r^2 + s^2 - 2*r*s*c := by
    nlinarith only [sq_nonneg (r-s), mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hc)]
  have he : r*s*(1-c^2) ≤ r^2 + s^2 - 2*r*s*c := by
    nlinarith only [sq_nonneg (r-s), mul_nonneg (mul_nonneg hr hs) (sq_nonneg (1-c))]
  by_cases h₁ : 1 < r
  · by_cases h₂ : 1 < s
    · simp only [if_pos h₁, if_pos h₂]
      calc
        _ = r * (r*s*(1-c^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he hr
    · simp [h₁, h₂, mul_nonneg hr hd]
  · simp [h₁]

-- This is the multiplier after averaging the squared H^(1/2)
-- translation increment against P_(2l), in angular-frequency units.
theorem annular_poisson_increment_symbol (l k : ℝ) (hk : 0 ≤ k) :
    2*k*(1 - Real.exp (-(2*l*k))) ≤ 4*l*k^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*l*k))) hk]

theorem annular_sqrt_product_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F H : X → ℝ) (hF : Integrable F μ) (hH : Integrable H μ)
    (hFn : ∀ z, 0 ≤ F z) (hHn : ∀ z, 0 ≤ H z) :
    (∫ z, Real.sqrt (F z * H z) ∂μ) ≤
      Real.sqrt ((∫ z, F z ∂μ) * ∫ z, H z ∂μ) := by
  have rootLp (b : X → ℝ) (hb : Integrable b μ) (hn : ∀ z, 0 ≤ b z) :
      MemLp (fun z => Real.sqrt (b z)) (ENNReal.ofReal (2:ℝ)) μ := by
    have hm : AEStronglyMeasurable (fun z => Real.sqrt (b z)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable
    have h2 : MemLp (fun z => Real.sqrt (b z)) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm hm).2
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hn _)] using hb
    simpa using h2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg (F z)))
    (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg (H z)))
    (rootLp F hF hFn) (rootLp H hH hHn)
  rw [Real.sqrt_mul (integral_nonneg hFn)]
  simp_rw [Real.sqrt_mul (hFn _)]
  simpa only [Real.rpow_ofNat, Real.sq_sqrt (hFn _), Real.sq_sqrt (hHn _),
    ← Real.sqrt_eq_rpow] using h

-- U = ||ω||₃, G = ||∇ω||₂², and S is the homogeneous H^(1/2) → L³ constant.
-- F = M₂ M₁ and H = M₂ M₁ - tr(Q₂Q₁).
theorem annular_fine_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F H : X → ℝ) (hF : Integrable F μ) (hH : Integrable H μ)
    (hFn : ∀ z, 0 ≤ F z) (hHn : ∀ z, 0 ≤ H z)
    {l U G S : ℝ} (hl : 0 ≤ l) (hU : 0 ≤ U) (hG : 0 ≤ G) (hS : 0 ≤ S)
    (hMass : (∫ z, F z ∂μ) ≤ U^3)
    (hInc : (∫ z, H z ∂μ) ≤ 4*S^2*l*U*G) :
    (∫ z, Real.sqrt (F z * H z) ∂μ) ≤ 2*S*Real.sqrt l*U^2*Real.sqrt G := by
  have hb := mul_le_mul hMass hInc (integral_nonneg hHn) (pow_nonneg hU 3)
  have he : U^3 * (4*S^2*l*U*G) = (2*S*Real.sqrt l*U^2*Real.sqrt G)^2 := calc
    _ = 4*S^2*(Real.sqrt l)^2*U^4*(Real.sqrt G)^2 := by
      rw [Real.sq_sqrt hl, Real.sq_sqrt hG]
      ring
    _ = _ := by ring
  exact (annular_sqrt_product_le μ F H hF hH hFn hHn).trans
    ((Real.sqrt_le_sqrt (hb.trans_eq he)).trans_eq (Real.sqrt_sq (by positivity)))
```
