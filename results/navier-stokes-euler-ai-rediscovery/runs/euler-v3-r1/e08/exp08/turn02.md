```lean
namespace SwirlWinding

theorem endpoint_winding_cost {F dF : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (horder : F b ≤ F a)
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (dF q) q)
    (hd : ContinuousOn dF (uIcc a b))
    (hpos : ∀ q ∈ Icc a b, 0 ≤ F q)
    (hK : ∀ q ∈ Icc a b, |dF q| ≤ K) :
    (F a - F b) ^ 2 ≤ 2 * K * ∫ q in a..b, F q := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have hD (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => -(F s ^ 2)) (2 * F q * (-dF q)) q := by
    convert ((hF q hq).pow 2).neg using 1 <;> simp <;> ring
  have cg : ContinuousOn (fun q => 2 * F q * (-dF q)) (uIcc a b) :=
    (continuousOn_const.mul cF).mul hd.neg
  have cu : ContinuousOn (fun q => (2 * K) * F q) (uIcc a b) :=
    continuousOn_const.mul cF
  have hi : (∫ q in a..b, 2 * F q * (-dF q)) ≤ ∫ q in a..b, (2 * K) * F q :=
    intervalIntegral.integral_mono_on hab cg.intervalIntegrable cu.intervalIntegrable
      (fun q hq => calc
        2 * F q * (-dF q) ≤ (2 * F q) * K :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hK q hq))
            (mul_nonneg (by norm_num) (hpos q hq))
        _ = (2 * K) * F q := by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD cg.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hi
  have hp := mul_nonneg (hpos b ⟨hab, le_rfl⟩) (sub_nonneg.mpr horder)
  nlinarith only [hi, hp]

theorem band_winding_cost {G : Set ℝ} {D A : ℝ → ℝ} {K E t : ℝ}
    (hG : MeasurableSet G) (hg : ∀ g ∈ G, 0 ≤ g) (hK : 0 ≤ K)
    (hD : IntegrableOn (fun g => g * D g ^ 2) G)
    (hA : IntegrableOn (fun g => g * A g) G)
    (hleg : ∀ g ∈ G, D g ^ 2 ≤ 2 * K * A g)
    (henergy : 2 * Real.pi * (∫ g in G, g * A g) ≤ E * t) :
    Real.pi * (∫ g in G, g * D g ^ 2) ≤ K * (E * t) := by
  have hAi : Integrable (fun g => g * A g) (volume.restrict G) := hA
  have hi : (∫ g in G, g * D g ^ 2) ≤ ∫ g in G, (2 * K) * (g * A g) := by
    apply integral_mono_ae hD (hAi.const_mul _)
    filter_upwards [ae_restrict_mem hG] with g hmem
    calc
      g * D g ^ 2 ≤ g * (2 * K * A g) :=
        mul_le_mul_of_nonneg_left (hleg g hmem) (hg g hmem)
      _ = (2 * K) * (g * A g) := by ring
  rw [integral_const_mul] at hi
  calc
    _ ≤ Real.pi * ((2 * K) * ∫ g in G, g * A g) :=
      mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    _ = K * (2 * Real.pi * ∫ g in G, g * A g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hK

theorem generated_strain_pairing {F W dW η₀ η₁ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (η₁ q - η₀ q) q)
    (hW : ∀ q ∈ uIcc a b, HasDerivAt W (dW q) q)
    (cη : ContinuousOn (fun q => η₁ q - η₀ q) (uIcc a b))
    (cdW : ContinuousOn dW (uIcc a b)) (ha : W a = 0) (hb : W b = 0) :
    (∫ q in a..b, W q * (η₁ q - η₀ q)) = -(∫ q in a..b, F q * dW q) := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun q hq => (hW q hq).continuousAt.continuousWithinAt
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => F s * W s)
        (W q * (η₁ q - η₀ q) + F q * dW q) q := by
    convert (hF q hq).mul (hW q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    ((cW.mul cη).add (cF.mul cdW)).intervalIntegrable
  rw [intervalIntegral.integral_add (cW.mul cη).intervalIntegrable
    (cF.mul cdW).intervalIntegrable] at he
  simpa only [ha, hb, mul_zero, sub_zero, add_eq_zero_iff_eq_neg] using he

end SwirlWinding
```
