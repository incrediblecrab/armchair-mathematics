```lean
open MeasureTheory Set

theorem strain_layer_cauchy {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {D : Set Z} {U Y : Z → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hu₀ : ∀ᵐ z ∂μ, 0 ≤ U z) (hy₀ : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hu : MemLp U 2 μ) (hy : MemLp Y 2 μ)
    (hlayer : (∫ z in D, (U z)^2 ∂μ) ≤ d * ∫ z, U z * Y z ∂μ) :
    (∫ z in D, (U z)^2 ∂μ) ≤
      d * (Real.sqrt (∫ z, (U z)^2 ∂μ) * Real.sqrt (∫ z, (Y z)^2 ∂μ)) := by
  have hu' : MemLp U (ENNReal.ofReal (2 : ℝ)) μ := by convert hu using 1 <;> norm_num
  have hy' : MemLp Y (ENNReal.ofReal (2 : ℝ)) μ := by convert hy using 1 <;> norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hu₀ hy₀ hu' hy'
  apply hlayer.trans (mul_le_mul_of_nonneg_left _ hd)
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_ofNat] using hcs

theorem strain_layer_rate {ν L A U Y F J R : ℝ} (hν : 0 < ν)
    (h : R + 2 * ν * Y^2 + 4 * J ≤
      2 * L * U^2 + 2 * A * U * Y + Real.sqrt 2 * Y * F) :
    R + ν * Y^2 + 4 * J ≤ (2 * L + 2 * A^2 / ν) * U^2 + F^2 / ν := by
  have hs : (Real.sqrt 2 * F)^2 = 2 * F^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hT : R + ν * Y^2 + 4 * J - 2 * L * U^2 ≤ (2 * A^2 * U^2 + F^2) / ν := by
    apply (le_div_iff₀ hν).2
    nlinarith only [mul_le_mul_of_nonneg_right h hν.le,
      sq_nonneg (ν * Y - 2 * A * U), sq_nonneg (ν * Y - Real.sqrt 2 * F), hs]
  calc
    _ ≤ 2 * L * U^2 + (2 * A^2 * U^2 + F^2) / ν := by linarith only [hT]
    _ = _ := by ring

theorem strain_layer_log_gronwall {a b K : ℝ} {X X' B G : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hx : ∀ t ∈ Icc a b, 0 ≤ X t)
    (hb : ∀ t ∈ Icc a b, 0 ≤ B t) (hg : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt X (X' t) t) (hc : ContinuousOn X' (Icc a b))
    (hr : ∀ t ∈ Icc a b, X' t ≤ B t * X t + G t)
    (hi : IntervalIntegrable (fun t => B t + G t / K) volume a b) :
    K + X b ≤ (K + X a) * Real.exp (∫ t in a..b, B t + G t / K) := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < K + X t :=
    add_pos_of_pos_of_nonneg hK (hx t ht)
  have hcX : ContinuousOn X (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcq : ContinuousOn (fun t => X' t / (K + X t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hc.div (continuousOn_const.add hcX) fun t ht => (hp t ht).ne'
  have hqi : IntervalIntegrable (fun t => X' t / (K + X t)) volume a b :=
    hcq.intervalIntegrable
  have hlog (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun r => Real.log (K + X r)) (X' t / (K + X t)) t := by
    rw [uIcc_of_le hab] at ht
    have hsum : HasDerivAt (fun r => K + X r) (X' t) t := by
      simpa using (hasDerivAt_const t K).add (hd t ht)
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log (hp t ht).ne').comp t hsum
  have hftc : (∫ t in a..b, X' t / (K + X t)) =
      Real.log (K + X b) - Real.log (K + X a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hqi
  have hm : (∫ t in a..b, X' t / (K + X t)) ≤ ∫ t in a..b, B t + G t / K := by
    apply intervalIntegral.integral_mono_on hab hqi hi
    intro t ht
    apply (div_le_iff₀ (hp t ht)).2
    nlinarith only [hr t ht, div_mul_cancel₀ (G t) hK.ne',
      mul_nonneg (hb t ht) hK.le, mul_nonneg (div_nonneg (hg t ht) hK.le) (hx t ht)]
  calc
    K + X b = Real.exp (Real.log (K + X b)) := (Real.exp_log (hp b ⟨hab, le_rfl⟩)).symm
    _ ≤ Real.exp (Real.log (K + X a) + ∫ t in a..b, B t + G t / K) :=
      Real.exp_le_exp.mpr (by linarith only [hftc, hm])
    _ = _ := by rw [Real.exp_add, Real.exp_log (hp a ⟨le_rfl, hab⟩)]
```
