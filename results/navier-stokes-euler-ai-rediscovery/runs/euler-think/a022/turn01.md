```lean
-- For a material vorticity vector Y, H is the pressure Hessian. If γ < 1,
-- a uniform upper bound on the initial correction and signed curvature excess
-- on the right gives a time-integrable bound on ‖Y b‖ as b approaches T.
theorem jacobi_signed_curvature_balance
    {Y U : ℝ → VortexTube.X} {H : ℝ → VortexTube.X →L[ℝ] VortexTube.X}
    {a b T γ : ℝ} (hab : a ≤ b) (hbT : b < T) (hγ : 0 ≤ γ)
    (hY : ∀ t ∈ uIcc a b, HasDerivAt Y (U t) t)
    (hU : ∀ t ∈ uIcc a b, HasDerivAt U (-(H t (Y t))) t)
    (cHY : ContinuousOn (fun t => H t (Y t)) (uIcc a b))
    (hn : ∀ t ∈ uIcc a b, 0 < ‖Y t‖) :
    let α := fun t => Inner.inner ℝ (Y t) (U t) / ‖Y t‖ ^ 2
    let Q := fun t => (‖U t‖ ^ 2 - Inner.inner ℝ (Y t) (H t (Y t))) /
      ‖Y t‖ ^ 2 - α t ^ 2
    let K := fun t => ((T - t) - (T - b) * Real.exp
      (2 * γ * (Real.log (T - b) - Real.log (T - t)))) / (1 + 2 * γ)
    (∀ t ∈ uIcc a b, 0 ≤ K t) ∧
      Real.log (‖Y b‖ / ‖Y a‖) + (∫ t in a..b, K t * (α t - γ / (T - t)) ^ 2) =
        γ * Real.log ((T - a) / (T - b)) + K a * (α a - γ / (T - a)) +
          ∫ t in a..b, K t * (Q t - γ * (1 + γ) / (T - t) ^ 2) := by
  let S := fun t : ℝ => T - t
  let D := fun t => Real.log (S b) - Real.log (S t)
  let W := fun t => Real.exp (2 * γ * D t)
  let K := fun t => (S t - S b * W t) / (1 + 2 * γ)
  let α := fun t => Inner.inner ℝ (Y t) (U t) / ‖Y t‖ ^ 2
  let Q := fun t => (‖U t‖ ^ 2 - Inner.inner ℝ (Y t) (H t (Y t))) /
    ‖Y t‖ ^ 2 - α t ^ 2
  let δ := fun t => α t - γ / S t
  let f := fun t => K t * (Q t - γ * (1 + γ) / S t ^ 2)
  let g := fun t => K t * δ t ^ 2
  change (∀ t ∈ uIcc a b, 0 ≤ K t) ∧
    Real.log (‖Y b‖ / ‖Y a‖) + (∫ t in a..b, g t) =
      γ * Real.log (S a / S b) + K a * δ a + ∫ t in a..b, f t
  have hm : 0 < 1 + 2 * γ := by linarith only [hγ]
  have hSb : 0 < S b := sub_pos.mpr hbT
  have hord (t : ℝ) (ht : t ∈ uIcc a b) : S b ≤ S t := by
    rw [uIcc_of_le hab] at ht
    exact sub_le_sub_left ht.2 T
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < S t := hSb.trans_le (hord t ht)
  constructor
  · intro t ht
    have hd : D t ≤ 0 := sub_nonpos.mpr (Real.log_le_log hSb (hord t ht))
    have hw : W t ≤ 1 := by
      simpa only [W, Real.exp_zero] using Real.exp_le_exp.mpr
        (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * γ by positivity) hd)
    have h := mul_le_mul_of_nonneg_left hw hSb.le
    rw [mul_one] at h
    exact div_nonneg (sub_nonneg.mpr (h.trans (hord t ht))) hm.le
  have dS (t : ℝ) : HasDerivAt S (-1) t := by
    simpa [S, Pi.sub_def, id] using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have dD (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt D (1 / S t) t := by
    convert (hasDerivAt_const t (Real.log (S b))).sub ((dS t).log (hp t ht).ne') using 1 <;>
      first | rfl | ring
  have dW (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt W (W t * (2 * γ / S t)) t := by
    convert ((dD t ht).const_mul (2 * γ)).exp using 1 <;>
      first | rfl | (dsimp only [W]; ring)
  have dK (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt K (2 * γ / S t * K t - 1) t := by
    convert ((dS t).sub ((dW t ht).const_mul (S b))).div_const (1 + 2 * γ) using 1 <;>
      first | rfl | (dsimp only [K]; field_simp [hm.ne', (hp t ht).ne'] <;> ring)
  have dα (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt α (Q t - α t ^ 2) t := by
    have hnum : HasDerivAt (fun s => Inner.inner ℝ (Y s) (U s))
        (‖U t‖ ^ 2 - Inner.inner ℝ (Y t) (H t (Y t))) t := by
      simpa only [real_inner_self_eq_norm_sq, inner_neg_right, sub_eq_add_neg, add_comm] using
        HasDerivAt.inner ℝ (hY t ht) (hU t ht)
    have dr := VortexTube.tangent_norm_rate (hY t ht) (hn t ht)
    convert hnum.div (dr.pow 2) (pow_ne_zero 2 (hn t ht).ne') using 1 <;>
      first | rfl | (simp only [Q, α, Nat.cast_ofNat, Nat.reduceSub, pow_one]
                     field_simp [(hn t ht).ne'] <;> ring)
  have dlogY (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => Real.log ‖Y s‖) (α t) t := by
    convert (VortexTube.tangent_norm_rate (hY t ht) (hn t ht)).log (hn t ht).ne' using 1 <;>
      first | rfl | (dsimp only [α]; field_simp [(hn t ht).ne'] <;> ring)
  have dδ (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt δ (Q t - α t ^ 2 - γ / S t ^ 2) t := by
    convert (dα t ht).sub ((hasDerivAt_const t γ).div (dS t) (hp t ht).ne') using 1 <;>
      first | rfl | ring
  let F := fun t => (Real.log ‖Y t‖ + γ * Real.log (S t)) + K t * δ t
  have dF (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F (f t - g t) t := by
    convert ((dlogY t ht).add (((dS t).log (hp t ht).ne').const_mul γ)).add
      ((dK t ht).mul (dδ t ht)) using 1 <;>
      first | rfl | (dsimp only [f, g, δ]; field_simp [(hp t ht).ne'] <;> ring)
  have cS : ContinuousOn S (uIcc a b) :=
    fun t _ => (dS t).continuousAt.continuousWithinAt
  have cK : ContinuousOn K (uIcc a b) :=
    fun t ht => (dK t ht).continuousAt.continuousWithinAt
  have cY : ContinuousOn Y (uIcc a b) :=
    fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have cU : ContinuousOn U (uIcc a b) :=
    fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have cα : ContinuousOn α (uIcc a b) :=
    fun t ht => (dα t ht).continuousAt.continuousWithinAt
  have cδ : ContinuousOn δ (uIcc a b) :=
    fun t ht => (dδ t ht).continuousAt.continuousWithinAt
  have cQ : ContinuousOn Q (uIcc a b) :=
    ((((cU.norm.pow 2).sub (cY.inner cHY)).div (cY.norm.pow 2)
      (fun t ht => pow_ne_zero 2 (hn t ht).ne'))).sub (cα.pow 2)
  have cf : ContinuousOn f (uIcc a b) :=
    cK.mul (cQ.sub (continuousOn_const.div (cS.pow 2)
      (fun t ht => pow_ne_zero 2 (hp t ht).ne')))
  have cg : ContinuousOn g (uIcc a b) := cK.mul (cδ.pow 2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := F) dF (cf.intervalIntegrable.sub cg.intervalIntegrable)
  rw [intervalIntegral.integral_sub cf.intervalIntegrable cg.intervalIntegrable] at he
  have kb : K b = 0 := by simp [K, W, D]
  simp only [F, kb, zero_mul, add_zero] at he
  rw [Real.log_div (hn b right_mem_uIcc).ne' (hn a left_mem_uIcc).ne',
    Real.log_div (hp a left_mem_uIcc).ne' hSb.ne']
  linarith only [he]
```
