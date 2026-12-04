```lean
theorem jacobi_logarithmic_pressure_primitive_bound
    {q w : ℝ → CircleCascade.X}
    {A H : ℝ → CircleCascade.X →L[ℝ] CircleCascade.X}
    {a b T : ℝ} (hab : a < b) (hb : b < T) (cA : Continuous A)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (w t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (-(H t (q t))) t)
    (hA : ∀ t ∈ Icc a b, HasDerivAt A (H t) t)
    (hsym : ∀ t ∈ Icc a b, ∀ x y : CircleCascade.X,
      Inner.inner ℝ (A t x) y = Inner.inner ℝ x (A t y)) :
    let F := fun t => (T - t) * (‖q t‖ ^ 2 +
      ‖(T - t) • (w t + A t (q t))‖ ^ 2)
    F b ≤ Real.exp (∫ t in a..b, (T - t) * ‖A t‖ ^ 2) * F a := by
  let Y := fun t => w t + A t (q t)
  let z := fun t => (T - t) • Y t
  let E := fun t => ‖q t‖ ^ 2 + ‖z t‖ ^ 2
  let F := fun t => (T - t) * E t
  let k := fun t => (T - t) * ‖A t‖ ^ 2
  let K := fun t => ∫ s in a..t, k s
  let B := fun t => Real.exp (-K t) * F t
  change F b ≤ Real.exp (K b) * F a
  have ck : Continuous k := (continuous_const.sub continuous_id).mul (cA.norm.pow 2)
  have dK (t : ℝ) : HasDerivAt K (k t) t := by
    first
    | exact ck.integral_hasDerivAt a t
    | exact (ck.integral_hasStrictDerivAt a t).hasDerivAt
    | exact intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable a t)
        ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt
  have dr (t : ℝ) : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have step (t : ℝ) (ht : t ∈ Icc a b) : ∃ d, HasDerivAt B d t ∧ d ≤ 0 := by
    let r := T - t
    have hr : 0 < r := sub_pos.mpr (ht.2.trans_lt hb)
    have hAq : HasDerivAt (fun s => A s (q s)) (H t (q t) + A t (w t)) t := by
      first
      | simpa [add_comm] using (hA t ht).clm_apply (hq t ht)
      | simpa [add_comm] using
          (((hA t ht).hasFDerivAt.clm_apply (hq t ht).hasFDerivAt).hasDerivAt)
    have hY : HasDerivAt Y (A t (w t)) t := by
      convert (hw t ht).add hAq using 1 <;> abel
    have hz : HasDerivAt z (-Y t + r • A t (w t)) t := by
      have h := (dr t).smul hY
      change HasDerivAt z _ t at h
      simpa [r, add_comm] using h
    let d := 2 * Inner.inner ℝ (q t) (w t) +
      2 * Inner.inner ℝ (z t) (-Y t + r • A t (w t))
    have hd : HasDerivAt E d t := by
      have h := (hq t ht).norm_sq.add hz.norm_sq
      change HasDerivAt E _ t at h
      simpa [d, real_inner_comm] using h
    have hF : HasDerivAt F (-E t + r * d) t := by
      have h := (dr t).mul hd
      change HasDerivAt F _ t at h
      simpa [r, add_comm, mul_comm] using h
    let L : CircleCascade.X →L[ℝ] CircleCascade.X := r • A t
    let u := q t + L (z t)
    let v := z t - L (q t)
    have hv : v = r • w t := by simp [v, L, z, Y, r, smul_add]
    have hy : r * Inner.inner ℝ (z t) (Y t) = ‖z t‖ ^ 2 := by
      calc
        _ = Inner.inner ℝ (z t) (r • Y t) := by rw [real_inner_smul_right]
        _ = _ := real_inner_self_eq_norm_sq _
    have hid : r * d = 2 * Inner.inner ℝ u v - 2 * ‖z t‖ ^ 2 := by
      rw [hv]
      simp only [d, u, L, ContinuousLinearMap.smul_apply, inner_add_left,
        inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_left]
      rw [hsym t ht (z t) (w t)]
      linear_combination -2 * hy
    have hcross : 2 * Inner.inner ℝ u v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have hn := sq_nonneg ‖u - v‖
      rw [← real_inner_self_eq_norm_sq] at hn
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hn
      linarith only [hn, real_inner_comm u v]
    have cap (y : CircleCascade.X) : Inner.inner ℝ (L y) (L y) ≤
        (r ^ 2 * ‖A t‖ ^ 2) * Inner.inner ℝ y y := by
      simp only [real_inner_self_eq_norm_sq]
      have h : ‖L y‖ ≤ (r * ‖A t‖) * ‖y‖ := by
        change ‖r • A t y‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((A t).le_opNorm y) hr.le
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    have sL (x y : CircleCascade.X) :
        Inner.inner ℝ (L x) y = Inner.inner ℝ x (L y) := by
      simp only [L, ContinuousLinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, hsym t ht]
    have hnorm : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (1 + r ^ 2 * ‖A t‖ ^ 2) * E t := by
      simp only [u, v, E, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right]
      linarith only [cap (q t), cap (z t), sL (q t) (z t), sL (z t) (q t)]
    have hbound : -E t + r * d ≤ k t * F t := by
      change -E t + r * d ≤ (r * ‖A t‖ ^ 2) * (r * E t)
      linarith only [hid, hcross, hnorm, sq_nonneg ‖z t‖]
    refine ⟨_, ((dK t).neg.exp).mul hF, ?_⟩
    dsimp only [Pi.neg_apply]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-K t)).le]
  have cB : ContinuousOn B (Icc a b) :=
    fun t ht => (step t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope B hab cB
    (fun t ht => (step t ⟨ht.1.le, ht.2.le⟩).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hn⟩ := step s ⟨hs.1.le, hs.2.le⟩
  rw [hd.deriv] at he
  have hend : B b ≤ B a := by
    have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
    linarith only [h, mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hab.le)]
  have h := mul_le_mul_of_nonneg_left hend (Real.exp_pos (K b)).le
  change Real.exp (K b) * (Real.exp (-K b) * F b) ≤
    Real.exp (K b) * (Real.exp (-K a) * F a) at h
  have ha : K a = 0 := by simp [K]
  simpa only [ha, neg_zero, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel] using h
```
