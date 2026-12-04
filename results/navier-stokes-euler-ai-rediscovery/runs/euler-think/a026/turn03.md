```lean
theorem material_chord_log_dini_majorant
    {Y W G : ℝ → EuclideanSpace ℝ (Fin 3)} {a b T B : ℝ}
    (hab : a < b) (hb : b < T)
    (dY : ∀ t ∈ Icc a b, HasDerivAt Y (W t) t)
    (dW : ∀ t ∈ Icc a b, HasDerivAt W (-G t) t)
    (cG : ContinuousOn G (Icc a b))
    (hne : ∀ t ∈ Icc a b, Y t ≠ 0) :
    let s := fun t => T - t
    let ℓ := fun t => 1 + Real.log (s a) - Real.log (s t)
    let σ := fun t => Inner.inner ℝ (Y t) (W t) / ‖Y t‖ ^ 2
    let κ := fun t =>
      (‖W t‖ ^ 2 - Inner.inner ℝ (Y t) (G t)) / ‖Y t‖ ^ 2 - σ t ^ 2
    (∀ t ∈ Icc a b,
      (∫ u in a..t, s u * (κ u - 2 / s u ^ 2)) + 6 * Real.log (ℓ t) ≤ B) →
    ‖Y b‖ ≤ s a * ‖Y a‖ * Real.exp (max 0 ((s a * σ a + B + 1) / 3)) /
      (s b * ℓ b ^ 2) ∧
    (∫ t in a..b, 1 / (s t * ℓ t ^ 2)) = 1 - 1 / ℓ b := by
  let s := fun t : ℝ => T - t
  let ℓ := fun t => 1 + Real.log (s a) - Real.log (s t)
  let H := fun t => Inner.inner ℝ (Y t) (W t)
  let N := fun t => ‖Y t‖ ^ 2
  let A := fun t => ‖W t‖ ^ 2 - Inner.inner ℝ (Y t) (G t)
  let σ := fun t => H t / N t
  let κ := fun t => A t / N t - σ t ^ 2
  let D := fun t => s t * (κ t - 2 / s t ^ 2)
  let q := fun t => σ t - 1 / s t
  let L := fun t => Real.log (s t * ‖Y t‖)
  let M := max 0 ((s a * σ a + B + 1) / 3)
  change (∀ t ∈ Icc a b, (∫ u in a..t, D u) + 6 * Real.log (ℓ t) ≤ B) →
    ‖Y b‖ ≤ s a * ‖Y a‖ * Real.exp M / (s b * ℓ b ^ 2) ∧
    (∫ t in a..b, 1 / (s t * ℓ t ^ 2)) = 1 - 1 / ℓ b
  intro budget
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have sp (t : ℝ) (ht : t ∈ Icc a b) : 0 < s t := sub_pos.mpr (ht.2.trans_lt hb)
  have yp (t : ℝ) (ht : t ∈ Icc a b) : 0 < ‖Y t‖ := norm_pos_iff.mpr (hne t ht)
  have np (t : ℝ) (ht : t ∈ Icc a b) : 0 < N t := sq_pos_of_pos (yp t ht)
  have ℓa : ℓ a = 1 := by simp [ℓ]
  have ℓone (t : ℝ) (ht : t ∈ Icc a b) : 1 ≤ ℓ t := by
    have h := Real.log_le_log (sp t ht) (show s t ≤ s a from sub_le_sub_left ht.1 T)
    dsimp only [ℓ]
    linarith only [h]
  have ℓp (t : ℝ) (ht : t ∈ Icc a b) : 0 < ℓ t := zero_lt_one.trans_le (ℓone t ht)
  have ds (t : ℝ) : HasDerivAt s (-1) t := by
    convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
      first | rfl | norm_num [s, Pi.sub_def, id]
  have dℓ (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt ℓ (1 / s t) t := by
    convert (hasDerivAt_const t (1 + Real.log (s a))).sub ((ds t).log (sp t ht).ne')
      using 1 <;> first | rfl | ring
  have dH (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt H (A t) t := by
    simpa [H, A, real_inner_self_eq_norm_sq, sub_eq_add_neg, add_comm] using
      (HasDerivAt.inner ℝ (dY t ht) (dW t ht))
  have dN (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt N (2 * H t) t := by
    simpa [N, H, real_inner_comm (W t) (Y t), mul_comm] using (dY t ht).norm_sq
  have dσ (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt σ (κ t - σ t ^ 2) t := by
    convert (dH t ht).div (dN t ht) (np t ht).ne' using 1 <;>
      first | rfl | (dsimp only [κ, σ]; field_simp [(np t ht).ne'] <;> ring)
  have dL (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt L (q t) t := by
    have dr := VortexTube.tangent_norm_rate (dY t ht) (yp t ht)
    convert ((ds t).mul dr).log (mul_ne_zero (sp t ht).ne' (yp t ht).ne') using 1
    all_goals
      first
      | rfl
      | simp only [q, σ, H, N, Pi.mul_apply]
        field_simp [(sp t ht).ne', (yp t ht).ne'] <;> ring
  let V := fun t => s t * σ t + 3 * L t
  have dV (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt V (D t - s t * q t ^ 2) t := by
    convert ((ds t).mul (dσ t ht)).add ((dL t ht).const_mul 3) using 1 <;>
      first | rfl | (dsimp only [D, q]; field_simp [(sp t ht).ne'] <;> ring)
  have cs : ContinuousOn s (Icc a b) := continuousOn_const.sub continuousOn_id
  have cy : ContinuousOn Y (Icc a b) := fun t ht => (dY t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (Icc a b) := fun t ht => (dW t ht).continuousAt.continuousWithinAt
  have cσ : ContinuousOn σ (Icc a b) := fun t ht => (dσ t ht).continuousAt.continuousWithinAt
  have cA : ContinuousOn A (Icc a b) := (cw.norm.pow 2).sub (cy.inner cG)
  have cκ : ContinuousOn κ (Icc a b) :=
    (cA.div (cy.norm.pow 2) (fun t ht => (np t ht).ne')).sub (cσ.pow 2)
  have cq : ContinuousOn q (Icc a b) :=
    cσ.sub (continuousOn_const.div cs (fun t ht => (sp t ht).ne'))
  have cD : ContinuousOn D (Icc a b) :=
    cs.mul (cκ.sub (continuousOn_const.div (cs.pow 2) (fun t ht => pow_ne_zero 2 (sp t ht).ne')))
  have step (t : ℝ) (ht : t ∈ Icc a b) : V t - V a ≤ ∫ u in a..t, D u := by
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hi := ((cD.sub (cs.mul (cq.pow 2))).mono hsub).intervalIntegrable
    calc
      V t - V a = ∫ u in a..t, D u - s u * q u ^ 2 :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := V) (f' := fun u => D u - s u * q u ^ 2)
          (fun u hu => dV u (hsub hu)) hi).symm
      _ ≤ _ := intervalIntegral.integral_mono_on ht.1 hi (cD.mono hsub).intervalIntegrable
        (fun u hu => sub_le_self _ (mul_nonneg (sp u ⟨hu.1, hu.2.trans ht.2⟩).le (sq_nonneg _)))
  let U := fun t => L t - L a + 2 * Real.log (ℓ t)
  let U' := fun t => q t + 2 / (s t * ℓ t)
  have dU (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt U (U' t) t := by
    convert ((dL t ht).sub_const (L a)).add (((dℓ t ht).log (ℓp t ht).ne').const_mul 2)
      using 1 <;> first | rfl | (dsimp only [U']; field_simp [(sp t ht).ne', (ℓp t ht).ne'] <;> ring)
  have barrier (t : ℝ) (ht : t ∈ Icc a b) : s t * U' t + 3 * (U t - M) ≤ 0 := by
    have hV := step t ht
    dsimp only [V] at hV
    have hM : (s a * σ a + B + 1) / 3 ≤ M := le_max_right _ _
    have h₂ : 2 / ℓ t ≤ 2 := (div_le_iff₀ (ℓp t ht)).2 (by linarith only [ℓone t ht])
    have hsU : s t * U' t = s t * σ t - 1 + 2 / ℓ t := by
      dsimp only [U', q]
      field_simp [(sp t ht).ne', (ℓp t ht).ne'] <;> ring
    rw [hsU]
    dsimp only [U]
    linarith only [hV, budget t ht, h₂, hM]
  let Z := fun t => (U t - M) / s t ^ 3
  let Z' := fun t => (s t * U' t + 3 * (U t - M)) / s t ^ 4
  have dZ (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Z (Z' t) t := by
    convert ((dU t ht).sub_const M).div ((ds t).pow 3) (pow_ne_zero 3 (sp t ht).ne') using 1
    all_goals
      first
      | rfl
      | simp only [Z', Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
        field_simp [(sp t ht).ne'] <;> ring
  have cZ : ContinuousOn Z (Icc a b) := fun t ht => (dZ t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Z Z' hab cZ
    (fun u hu => dZ u ⟨hu.1.le, hu.2.le⟩)
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hn : Z' t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (barrier t ht') (pow_nonneg (sp t ht').le 4)
  rw [he] at hn
  have hdif := (div_le_iff₀ (sub_pos.mpr hab)).1 hn
  have hUa : U a = 0 := by simp [U, ℓa]
  have hZa : Z a ≤ 0 := by
    change (U a - M) / s a ^ 3 ≤ 0
    rw [hUa]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _))
      (pow_nonneg (sp a ha').le 3)
  have hZb : Z b ≤ 0 := by linarith only [hdif, hZa]
  have hUb : U b ≤ M := by
    change (U b - M) / s b ^ 3 ≤ 0 at hZb
    have h := (div_le_iff₀ (pow_pos (sp b hb') 3)).1 hZb
    linarith only [h]
  constructor
  · have hp := mul_pos (sp b hb') (yp b hb')
    have hp₂ := pow_pos (ℓp b hb') 2
    have hlog : Real.log ((s b * ‖Y b‖) * ℓ b ^ 2) ≤ Real.log (s a * ‖Y a‖) + M := by
      rw [Real.log_mul hp.ne' hp₂.ne', Real.log_pow]
      change L b + 2 * Real.log (ℓ b) ≤ L a + M
      dsimp only [U] at hUb
      linarith only [hUb]
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (mul_pos hp hp₂), Real.exp_add, Real.exp_log (mul_pos (sp a ha') (yp a ha'))] at h
    apply (le_div_iff₀ (mul_pos (sp b hb') hp₂)).2
    calc
      ‖Y b‖ * (s b * ℓ b ^ 2) = s b * ‖Y b‖ * ℓ b ^ 2 := by ring
      _ ≤ _ := h
  · have cℓ : ContinuousOn ℓ (Icc a b) :=
      fun t ht => (dℓ t ht).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun t => 1 / (s t * ℓ t ^ 2)) (Icc a b) :=
      continuousOn_const.div (cs.mul (cℓ.pow 2))
        (fun t ht => mul_ne_zero (sp t ht).ne' (pow_ne_zero 2 (ℓp t ht).ne'))
    have hd (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt (fun u => -(1 / ℓ u)) (1 / (s t * ℓ t ^ 2)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).div (dℓ t ht) (ℓp t ht).ne').neg using 1 <;>
        first | rfl | (field_simp [(sp t ht).ne', (ℓp t ht).ne'] <;> ring)
    have hsub : uIcc a b ⊆ Icc a b := by rw [uIcc_of_le hab.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht))
      (hc.mono hsub).intervalIntegrable, ℓa] <;> ring
```
