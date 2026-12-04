```lean
theorem jacobi_subcritical_of_pressure_primitive
    {q w : ℝ → CircleCascade.X}
    {A H : ℝ → CircleCascade.X →L[ℝ] CircleCascade.X}
    {a b T : ℝ} (hab : a < b) (hb : b < T)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (w t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (-(H t (q t))) t)
    (hA : ∀ t ∈ Icc a b, HasDerivAt A (H t) t)
    (hsym : ∀ t ∈ Icc a b, ∀ x y : CircleCascade.X,
      Inner.inner ℝ (A t x) y = Inner.inner ℝ x (A t y))
    (hsize : ∀ t ∈ Icc a b, ((T - t) * ‖A t‖) ^ 2 ≤ 11 / 10) :
    (T - b) ^ (19 / 10 : ℝ) * ‖q b‖ ^ 2 ≤
      (7 / 5 : ℝ) * (T - a) ^ (19 / 10 : ℝ) *
        (‖q a‖ ^ 2 + ‖(T - a) • (w a + A a (q a))‖ ^ 2) := by
  let s : ℝ := 19 / 10
  let Y := fun t => w t + A t (q t)
  let z := fun t => (T - t) • Y t
  let E := fun t => ‖q t‖ ^ 2 + ‖z t‖ ^ 2 + (1 / 3 : ℝ) * Inner.inner ℝ (q t) (z t)
  let B := fun t => (T - t) ^ s * E t
  have young (x y : CircleCascade.X) :
      2 * Inner.inner ℝ x y ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hn := sq_nonneg ‖x - y‖
    rw [← real_inner_self_eq_norm_sq] at hn
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hn
    linarith only [hn, real_inner_comm x y]
  have dr (t : ℝ) : HasDerivAt (fun x : ℝ => T - x) (-1) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have step (t : ℝ) (ht : t ∈ Icc a b) : ∃ d, HasDerivAt B d t ∧ d ≤ 0 := by
    let r := T - t
    have hr : 0 < r := sub_pos.mpr (ht.2.trans_lt hb)
    let L : CircleCascade.X →L[ℝ] CircleCascade.X := r • A t
    let e := -Y t + r • A t (w t)
    let v := r • w t
    let j := -z t + L v
    let u := q t + L (z t)
    have hAq : HasDerivAt (fun x => A x (q x)) (H t (q t) + A t (w t)) t := by
      simpa [add_comm] using (hA t ht).clm_apply (hq t ht)
    have hY : HasDerivAt Y (A t (w t)) t := by
      convert (hw t ht).add hAq using 1 <;> abel
    have hz : HasDerivAt z e t := by
      have h := (dr t).smul hY
      change HasDerivAt z _ t at h
      simpa [e, r, add_comm] using h
    have hC : HasDerivAt (fun x => Inner.inner ℝ (q x) (z x))
        (Inner.inner ℝ (w t) (z t) + Inner.inner ℝ (q t) e) t := by
      simpa only [add_comm] using HasDerivAt.inner ℝ (hq t ht) hz
    let d := 2 * Inner.inner ℝ (q t) (w t) + 2 * Inner.inner ℝ (z t) e +
      (1 / 3 : ℝ) * (Inner.inner ℝ (w t) (z t) + Inner.inner ℝ (q t) e)
    have hE : HasDerivAt E d t := by
      have h := ((hq t ht).norm_sq.add hz.norm_sq).add (hC.const_mul (1 / 3 : ℝ))
      change HasDerivAt E _ t at h
      simpa [d, real_inner_comm] using h
    have sL (x y : CircleCascade.X) : Inner.inner ℝ (L x) y = Inner.inner ℝ x (L y) := by
      simp only [L, ContinuousLinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, hsym t ht]
    have veq : v = z t - L (q t) := by simp [v, z, Y, L, r, smul_add]
    have jeq : r • e = j := by
      simp only [e, j, v, L, z, r, smul_add, smul_neg, ContinuousLinearMap.smul_apply,
        map_smul] <;> rfl
    have hcore : Inner.inner ℝ (q t) v + Inner.inner ℝ (z t) j =
        Inner.inner ℝ u v - ‖z t‖ ^ 2 := by
      simp only [j, u, inner_add_left, inner_add_right, inner_neg_right, sL,
        real_inner_self_eq_norm_sq]
      ring
    have hvir : Inner.inner ℝ v (z t) + Inner.inner ℝ (q t) j =
        ‖z t‖ ^ 2 - Inner.inner ℝ (q t) (z t) - ‖L (q t)‖ ^ 2 := by
      simp only [j, inner_add_right, inner_neg_right]
      rw [← sL (q t) v, veq]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hd' : r * d = 2 * (Inner.inner ℝ (q t) v + Inner.inner ℝ (z t) j) +
        (1 / 3 : ℝ) * (Inner.inner ℝ v (z t) + Inner.inner ℝ (q t) j) := by
      rw [← jeq]
      simp only [d, v, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hcore, hvir] at hd'
    have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 =
        ‖q t‖ ^ 2 + ‖z t‖ ^ 2 + ‖L (q t)‖ ^ 2 + ‖L (z t)‖ ^ 2 := by
      rw [veq]
      simp only [u, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]
      linarith only [sL (q t) (z t), sL (z t) (q t)]
    have cap (y : CircleCascade.X) : ‖L y‖ ^ 2 ≤ (11 / 10 : ℝ) * ‖y‖ ^ 2 := by
      have h : ‖L y‖ ≤ (r * ‖A t‖) * ‖y‖ := by
        change ‖r • A t y‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((A t).le_opNorm y) hr.le
      calc
        ‖L y‖ ^ 2 ≤ ((r * ‖A t‖) * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (r * ‖A t‖) ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hsize t ht) (sq_nonneg _)
    have hthree : ‖(3 : ℝ) • z t‖ ^ 2 = 9 * ‖z t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hm := sq_nonneg ‖q t + (3 : ℝ) • z t‖
    rw [← real_inner_self_eq_norm_sq] at hm
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hthree] at hm
    have hbound : r * d ≤ s * E t := by
      dsimp only [s, E]
      linarith only [hd', young u v, hsum, cap (q t), cap (z t), hm,
        real_inner_comm (q t) (z t), sq_nonneg ‖q t‖, sq_nonneg ‖z t‖]
    have hp : HasDerivAt (fun x : ℝ => x ^ s) (s * r ^ (s - 1)) r := by
      first
      | exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      | exact (Real.hasStrictDerivAt_rpow_const (Or.inl hr.ne')).hasDerivAt
      | exact?
    have hB : HasDerivAt B (-(s * r ^ (s - 1)) * E t + r ^ s * d) t := by
      have h := (hp.comp t (dr t)).mul hE
      change HasDerivAt B _ t at h
      convert h using 1 <;> dsimp only [Function.comp_apply, r] <;> ring
    refine ⟨_, hB, ?_⟩
    have he : r ^ s = r ^ (s - 1) * r := by
      calc
        r ^ s = r ^ ((s - 1) + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hr.le (s - 1))]
  have cB : ContinuousOn B (Icc a b) :=
    fun t ht => (step t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope B hab cB
    (fun t ht => (step t ⟨ht.1.le, ht.2.le⟩).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hn⟩ := step t ⟨ht.1.le, ht.2.le⟩
  rw [hd.deriv] at he
  have hend : B b ≤ B a := by
    have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
    linarith only [h, mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hab.le)]
  have low : (5 / 6 : ℝ) * ‖q b‖ ^ 2 ≤ E b := by
    have h := young (q b) (-z b)
    rw [inner_neg_right, norm_neg] at h
    dsimp only [E]
    linarith only [h, sq_nonneg ‖z b‖]
  have high : E a ≤ (7 / 6 : ℝ) * (‖q a‖ ^ 2 + ‖z a‖ ^ 2) := by
    dsimp only [E]
    linarith only [young (q a) (z a)]
  change (T - b) ^ s * ‖q b‖ ^ 2 ≤
    (7 / 5 : ℝ) * (T - a) ^ s * (‖q a‖ ^ 2 + ‖z a‖ ^ 2)
  change (T - b) ^ s * E b ≤ (T - a) ^ s * E a at hend
  linarith only [hend,
    mul_le_mul_of_nonneg_left low (Real.rpow_nonneg (sub_nonneg.mpr hb.le) s),
    mul_le_mul_of_nonneg_left high (Real.rpow_nonneg (sub_nonneg.mpr (hab.trans hb).le) s)]
```
