```lean
open CircleCascade in
theorem jacobi_shifted_pressure_bound
    {a b T β L : ℝ} (hab : a < b) (hbT : b < T) (hβ : 0 < β)
    {q w : ℝ → X} {H : ℝ → X →L[ℝ] X}
    (cq : ContinuousOn q (Icc a b)) (cw : ContinuousOn w (Icc a b))
    (hq : ∀ t ∈ Ioo a b, HasDerivAt q (w t) t)
    (hw : ∀ t ∈ Ioo a b, HasDerivAt w (-(H t (q t))) t)
    (hp : ∀ t ∈ Ioo a b,
      ‖(L ^ 2 * β * (β + 1)) • q t - (T - t) ^ 2 • (H t (q t))‖ ≤
        (2 * L * β * (β + 1)) * ‖q t‖) :
    (T - b) ^ (2 * β) *
        (L ^ 2 * β * (β + 1) * ‖q b‖ ^ 2 + (T - b) ^ 2 * ‖w b‖ ^ 2) ≤
      (T - a) ^ (2 * β) *
        (L ^ 2 * β * (β + 1) * ‖q a‖ ^ 2 + (T - a) ^ 2 * ‖w a‖ ^ 2) := by
  let c := L ^ 2 * β * (β + 1)
  let r := fun t : ℝ => T - t
  let B := fun t : ℝ => c • q t - r t ^ 2 • (H t (q t))
  let E := fun t : ℝ => c * ‖q t‖ ^ 2 + r t ^ 2 * ‖w t‖ ^ 2
  let D := fun t : ℝ => 2 * Inner.inner ℝ (w t) (B t) - 2 * r t * ‖w t‖ ^ 2
  let m := fun t : ℝ => Real.exp (Real.log (r t) * (2 * β))
  let F := fun t : ℝ => m t * E t
  have rp (t : ℝ) (ht : t ∈ Icc a b) : 0 < r t :=
    sub_pos.mpr (lt_of_le_of_lt ht.2 hbT)
  have cr : ContinuousOn r (Icc a b) := continuousOn_const.sub continuousOn_id
  have clog : ContinuousOn (fun t => Real.log (r t) * (2 * β)) (Icc a b) :=
    (cr.log (fun t ht => (rp t ht).ne')).mul continuousOn_const
  have cm : ContinuousOn m (Icc a b) :=
    Real.continuous_exp.comp_continuousOn clog
  have cE : ContinuousOn E (Icc a b) :=
    (continuousOn_const.mul (cq.norm.pow 2)).add ((cr.pow 2).mul (cw.norm.pow 2))
  have cF : ContinuousOn F (Icc a b) := cm.mul cE
  have dr (t : ℝ) : HasDerivAt r (-1) t := by
    convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
      first | rfl | norm_num [r, Pi.sub_def, id]
  have dE (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt E (D t) t := by
    convert ((hq t ht).norm_sq.const_mul c).add
      (((dr t).pow 2).mul (hw t ht).norm_sq) using 1 <;>
      first | rfl | (simp [D, B, inner_sub_right, real_inner_smul_right, real_inner_comm] <;> ring)
  have dF (t : ℝ) (ht : t ∈ Ioo a b) :
      ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    have hr := rp t ⟨ht.1.le, ht.2.le⟩
    have hs : Inner.inner ℝ (w t) (B t) ≤
        ‖w t‖ * ((2 * L * β * (β + 1)) * ‖q t‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hp t ht) (norm_nonneg _))
    have hwork := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * r t by positivity)
    have hsq := mul_nonneg (show 0 ≤ 2 * (β + 1) by positivity)
      (sq_nonneg (r t * ‖w t‖ - L * β * ‖q t‖))
    have hrate : r t * D t ≤ (2 * β) * E t := by
      dsimp only [D, E, c]
      nlinarith only [hwork, hsq]
    have dm : HasDerivAt m (m t * (-(2 * β) / r t)) t := by
      convert (((dr t).log hr.ne').mul_const (2 * β)).exp using 1 <;>
        first | rfl | (dsimp [m]; ring)
    have hd : HasDerivAt F (m t / r t * (r t * D t - (2 * β) * E t)) t := by
      convert dm.mul (dE t ht) using 1 <;>
        first | rfl | (field_simp [hr.ne'] <;> ring)
    exact ⟨_, hd, mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.exp_pos _).le hr.le) (sub_nonpos.mpr hrate)⟩
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope F hab cF
    (fun s hs => (dF s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hn⟩ := dF t ht
  rw [hd.deriv] at he
  have hs := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  have hend : F b ≤ F a := by
    linarith only [hs, mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hab.le)]
  change (T - b) ^ (2 * β) * E b ≤ (T - a) ^ (2 * β) * E a
  rw [Real.rpow_def_of_pos (sub_pos.mpr hbT),
    Real.rpow_def_of_pos (sub_pos.mpr (hab.trans hbT))]
  exact hend
```
