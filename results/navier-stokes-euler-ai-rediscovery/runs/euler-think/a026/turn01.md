```lean
/-- For a material chord, `Y` is the separation, `W` the velocity difference,
and `G` the pressure-gradient difference, all taken in the same order. -/
theorem material_chord_critical_log_balance
    {Y W G : ℝ → EuclideanSpace ℝ (Fin 3)} {a b T : ℝ}
    (hab : a ≤ b) (hb : b < T)
    (dY : ∀ t ∈ uIcc a b, HasDerivAt Y (W t) t)
    (dW : ∀ t ∈ uIcc a b, HasDerivAt W (-G t) t)
    (cG : ContinuousOn G (uIcc a b))
    (hne : ∀ t ∈ uIcc a b, Y t ≠ 0) :
    let s := fun t => T - t
    let σ := fun t => Inner.inner ℝ (Y t) (W t) / ‖Y t‖ ^ 2
    let κ := fun t =>
      (‖W t‖ ^ 2 - Inner.inner ℝ (Y t) (G t)) / ‖Y t‖ ^ 2 - σ t ^ 2
    let K := fun t => (s t ^ 3 - s b ^ 3) / (3 * s t ^ 2)
    Real.log ((s b * ‖Y b‖) / (s a * ‖Y a‖)) =
      K a * (σ a - 1 / s a) +
        ∫ t in a..b, K t * (κ t - 2 / s t ^ 2 - (σ t - 1 / s t) ^ 2) := by
  let s := fun t : ℝ => T - t
  let H := fun t => Inner.inner ℝ (Y t) (W t)
  let N := fun t => ‖Y t‖ ^ 2
  let A := fun t => ‖W t‖ ^ 2 - Inner.inner ℝ (Y t) (G t)
  let σ := fun t => H t / N t
  let κ := fun t => A t / N t - σ t ^ 2
  let d := fun t => σ t - 1 / s t
  let F := fun t => κ t - 2 / s t ^ 2 - d t ^ 2
  let K := fun t => (s t ^ 3 - s b ^ 3) / (3 * s t ^ 2)
  change Real.log ((s b * ‖Y b‖) / (s a * ‖Y a‖)) =
    K a * d a + ∫ t in a..b, K t * F t
  have sp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < s t := by
    rw [uIcc_of_le hab] at ht
    exact sub_pos.mpr (ht.2.trans_lt hb)
  have yp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < ‖Y t‖ := norm_pos_iff.mpr (hne t ht)
  have np (t : ℝ) (ht : t ∈ uIcc a b) : 0 < N t := sq_pos_of_pos (yp t ht)
  have ds (t : ℝ) : HasDerivAt s (-1) t := by
    convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
      first | rfl | norm_num [s, Pi.sub_def, id]
  have dH (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt H (A t) t := by
    simpa [H, A, real_inner_self_eq_norm_sq, sub_eq_add_neg, add_comm] using
      (HasDerivAt.inner ℝ (dY t ht) (dW t ht))
  have dN (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt N (2 * H t) t := by
    simpa [N, H, real_inner_comm (W t) (Y t), mul_comm] using (dY t ht).norm_sq
  have dσ (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt σ (κ t - σ t ^ 2) t := by
    convert (dH t ht).div (dN t ht) (np t ht).ne' using 1 <;>
      first | rfl | (dsimp only [κ, σ]; field_simp [(np t ht).ne'] <;> ring)
  have dd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt d (F t - 2 * d t / s t) t := by
    have di : HasDerivAt (fun x => 1 / s x) (1 / s t ^ 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).div (ds t) (sp t ht).ne' using 1 <;>
        first | rfl | ring
    convert (dσ t ht).sub di using 1 <;>
      first | rfl | (dsimp only [F, d]; field_simp [(sp t ht).ne'] <;> ring)
  have dK (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt K (2 * K t / s t - 1) t := by
    have hd : (3 : ℝ) * s t ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (sp t ht).ne')
    convert (((ds t).pow 3).sub_const (s b ^ 3)).div
      (((ds t).pow 2).const_mul (3 : ℝ)) hd using 1 <;>
      first | rfl | (simp only [K, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub];
        field_simp [(sp t ht).ne'] <;> ring)
  have dlog (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => Real.log (s x * ‖Y x‖)) (d t) t := by
    have dr := VortexTube.tangent_norm_rate (dY t ht) (yp t ht)
    convert ((ds t).mul dr).log (mul_ne_zero (sp t ht).ne' (yp t ht).ne') using 1 <;>
      first | rfl | (simp only [d, σ, H, N, Pi.mul_apply];
        field_simp [(sp t ht).ne', (yp t ht).ne'] <;> ring)
  have dbal (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => Real.log (s x * ‖Y x‖) + K x * d x) (K t * F t) t := by
    convert (dlog t ht).add ((dK t ht).mul (dd t ht)) using 1 <;> first | rfl | ring
  have cy : ContinuousOn Y (uIcc a b) :=
    fun t ht => (dY t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (uIcc a b) :=
    fun t ht => (dW t ht).continuousAt.continuousWithinAt
  have cs : ContinuousOn s (uIcc a b) := continuousOn_const.sub continuousOn_id
  have cσ : ContinuousOn σ (uIcc a b) :=
    fun t ht => (dσ t ht).continuousAt.continuousWithinAt
  have cκ : ContinuousOn κ (uIcc a b) :=
    ((((cw.norm.pow 2).sub (cy.inner cG)).div (cy.norm.pow 2)
      (fun t ht => (np t ht).ne'))).sub (cσ.pow 2)
  have cd : ContinuousOn d (uIcc a b) :=
    fun t ht => (dd t ht).continuousAt.continuousWithinAt
  have cF : ContinuousOn F (uIcc a b) :=
    (cκ.sub (continuousOn_const.div (cs.pow 2)
      (fun t ht => pow_ne_zero 2 (sp t ht).ne'))).sub (cd.pow 2)
  have cK : ContinuousOn K (uIcc a b) :=
    fun t ht => (dK t ht).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dbal (cK.mul cF).intervalIntegrable
  have hKb : K b = 0 := by simp [K]
  simp only [hKb, zero_mul, add_zero] at he
  rw [Real.log_div (mul_pos (sp b right_mem_uIcc) (yp b right_mem_uIcc)).ne'
    (mul_pos (sp a left_mem_uIcc) (yp a left_mem_uIcc)).ne']
  linarith only [he]
```
