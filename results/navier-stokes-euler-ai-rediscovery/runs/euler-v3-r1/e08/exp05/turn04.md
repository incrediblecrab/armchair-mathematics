```lean
namespace MaterialTurn

open VortexTube

theorem material_stretch_rate {Y : ℝ → X} {w : X} {t : ℝ}
    (hY : HasDerivAt Y w t) (hn : 0 < ‖Y t‖) :
    HasDerivAt (fun s => ‖Y s‖)
      (Inner.inner ℝ w ((‖Y t‖)⁻¹ • Y t)) t := by
  convert VortexTube.tangent_norm_rate hY hn using 1
  rw [real_inner_smul_right, real_inner_comm w (Y t), div_eq_mul_inv, mul_comm]

theorem band_rate_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (v k : A → X) {rate E : ℝ} (hE : 0 < E)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hk : Integrable (fun x => ‖k x‖ ^ 2) μ)
    (hc : Integrable (fun x => Inner.inner ℝ (v x) (k x)) μ)
    (energy : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ E)
    (balance : rate = -(∫ x, Inner.inner ℝ (v x) (k x) ∂μ)) :
    |rate| ≤ Real.sqrt E * Real.sqrt (∫ x, ‖k x‖ ^ 2 ∂μ) := by
  let B := ∫ x, Inner.inner ℝ (v x) (k x) ∂μ
  let K := ∫ x, ‖k x‖ ^ 2 ∂μ
  have poly (a : ℝ) : (2 * a) * B ≤ a ^ 2 * E + K := by
    have point (x : A) :
        (2 * a) * Inner.inner ℝ (v x) (k x) ≤ a ^ 2 * ‖v x‖ ^ 2 + ‖k x‖ ^ 2 := by
      have hi : a * Inner.inner ℝ (v x) (k x) ≤ |a| * (‖v x‖ * ‖k x‖) := calc
        _ ≤ |a * Inner.inner ℝ (v x) (k x)| := le_abs_self _
        _ = |a| * |Inner.inner ℝ (v x) (k x)| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg a)
      have hs := sq_nonneg (|a| * ‖v x‖ - ‖k x‖)
      rw [sub_sq, mul_pow, sq_abs] at hs
      linarith only [hi, hs]
    calc
      (2 * a) * B = ∫ x, (2 * a) * Inner.inner ℝ (v x) (k x) ∂μ := by
        rw [integral_const_mul]
      _ ≤ ∫ x, a ^ 2 * ‖v x‖ ^ 2 + ‖k x‖ ^ 2 ∂μ :=
        integral_mono_ae (hc.const_mul _) ((hv.const_mul _).add hk)
          (Filter.Eventually.of_forall point)
      _ = a ^ 2 * (∫ x, ‖v x‖ ^ 2 ∂μ) + K := by
        rw [integral_add (hv.const_mul _) hk, integral_const_mul]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left energy (sq_nonneg a)) K
  let a := B / E
  have ha : a * E = B := div_mul_cancel₀ _ hE.ne'
  have hdisc : B ^ 2 ≤ E * K := calc
    B ^ 2 = (2 * a * B - a ^ 2 * E) * E := by rw [← ha]; ring
    _ ≤ K * E := mul_le_mul_of_nonneg_right (by linarith only [poly a]) hE.le
    _ = _ := mul_comm _ _
  rw [balance, abs_neg]
  change |B| ≤ Real.sqrt E * Real.sqrt K
  calc
    |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (E * K) := Real.sqrt_le_sqrt hdisc
    _ = _ := Real.sqrt_mul hE.le K

end MaterialTurn
```
