```lean
open scoped RealInnerProductSpace
open CircleCascade in
theorem material_chord_pressure_bound
    {q u a : ℝ → X} {K B : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (cq : ContinuousOn q (Icc 0 t)) (cu : ContinuousOn u (Icc 0 t))
    (dq : ∀ s ∈ Ioo 0 t, HasDerivAt q (u s) s)
    (du : ∀ s ∈ Ioo 0 t, HasDerivAt u (a s) s)
    (cB : ContinuousOn B (Icc 0 t))
    (dB : ∀ s ∈ Ioo 0 t, HasDerivAt B ((T - s) * K s) s)
    (hK : ∀ s ∈ Ioo 0 t, 0 ≤ K s)
    (hpressure : ∀ c ∈ Icc 0 t, ∀ s ∈ Ioo 0 c,
      ⟪q c, a s⟫ ≤ ‖q c‖ * K s * ‖q s‖) :
    ‖q t‖ ≤ (‖q 0‖ + t * ‖u 0‖) * Real.exp (B t - B 0) := by
  let W : ℝ → ℝ := fun s => Real.exp (B s - B 0)
  have wp (s : ℝ) : 0 < W s := Real.exp_pos _
  have w0 : W 0 = 1 := by simp [W]
  have cw : ContinuousOn W (Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn (cB.sub continuousOn_const)
  have dw (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt W (W s * ((T - s) * K s)) s := by
    simpa [W, mul_comm] using ((dB s hs).sub (hasDerivAt_const s (B 0))).exp
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) t).Nonempty from ⟨0, le_rfl, ht⟩)
    (cq.norm.div cw (fun s _ => (wp s).ne'))
  let M := ‖q c‖ / W c
  let C := ‖q 0‖ + t * ‖u 0‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  have hq (s : ℝ) (hs : s ∈ Icc 0 t) : ‖q s‖ ≤ M * W s := by
    apply (div_le_iff₀ (wp s)).mp
    first
    | exact hmax hs
    | exact hmax s hs
    | exact (isMaxOn_iff.mp hmax) s hs
  have hqc : ‖q c‖ = M * W c :=
    (div_eq_iff (wp c).ne').mp (show ‖q c‖ / W c = M from rfl)
  suffices hMC : M ≤ C from
    (hq t ⟨ht, le_rfl⟩).trans (mul_le_mul_of_nonneg_right hMC (wp t).le)
  by_cases hc0 : c = 0
  · change ‖q c‖ / W c ≤ C
    rw [hc0, w0, div_one]
    exact le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
  by_cases hn : ‖q c‖ = 0
  · simpa only [M, hn, zero_div] using hC
  have hcp : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
  have hnp : 0 < ‖q c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have hsub : Icc 0 c ⊆ Icc 0 t := fun _ hs => ⟨hs.1, hs.2.trans hc.2⟩
  have hinside {s : ℝ} (hs : s ∈ Ioo 0 c) : s ∈ Ioo 0 t :=
    ⟨hs.1, hs.2.trans_le hc.2⟩
  let z : ℝ → X := fun s => q s + (c - s) • u s
  have cz : ContinuousOn z (Icc 0 c) :=
    (cq.mono hsub).add ((continuousOn_const.sub continuousOn_id).smul (cu.mono hsub))
  have dz (s : ℝ) (hs : s ∈ Ioo 0 c) :
      HasDerivAt z ((c - s) • a s) s := by
    convert (dq s (hinside hs)).add
      (((hasDerivAt_const s c).sub (hasDerivAt_id s)).smul (du s (hinside hs))) using 1
    all_goals first | rfl | (funext y; rfl) | (simp [z] <;> abel)
    all_goals funext y; simp [Pi.add_apply, Pi.smul_apply]
  let L : X →L[ℝ] ℝ := innerSL ℝ (q c)
  let F : ℝ → ℝ := fun s => L (z s) - (‖q c‖ * M) * W s
  let D : ℝ → ℝ := fun s =>
    (c - s) * L (a s) - (‖q c‖ * M) * (W s * ((T - s) * K s))
  have cF : ContinuousOn F (Icc 0 c) :=
    (L.continuous.comp_continuousOn cz).sub (continuousOn_const.mul (cw.mono hsub))
  have dF (s : ℝ) (hs : s ∈ Ioo 0 c) : HasDerivAt F (D s) s := by
    have hL : HasDerivAt (fun y => L (z y)) (L ((c - s) • a s)) s := by
      first
      | exact L.hasFDerivAt.comp_hasDerivAt s (dz s hs)
      | exact (RCLike.reCLM : ℝ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (L.hasFDerivAt.comp_hasDerivAt s (dz s hs))
    have hval : L ((c - s) • a s) = (c - s) * L (a s) := by simp [smul_eq_mul]
    rw [hval] at hL
    have hw : HasDerivAt (fun y => (‖q c‖ * M) * W y)
        ((‖q c‖ * M) * (W s * ((T - s) * K s))) s :=
      (dw s (hinside hs)).const_mul _
    exact hL.sub hw
  have hD (s : ℝ) (hs : s ∈ Ioo 0 c) : D s ≤ 0 := by
    have hk := hK s (hinside hs)
    have hst : s ≤ T := (hinside hs).2.le.trans htT
    have hp : L (a s) ≤ ‖q c‖ * K s * ‖q s‖ := hpressure c hc s hs
    apply sub_nonpos.mpr
    calc
      (c - s) * L (a s) ≤ (c - s) * (‖q c‖ * K s * ‖q s‖) :=
        mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2.le)
      _ ≤ (T - s) * (‖q c‖ * K s * ‖q s‖) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right (hc.2.trans htT) _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) hk) (norm_nonneg _))
      _ = ((T - s) * (‖q c‖ * K s)) * ‖q s‖ := by ring
      _ ≤ ((T - s) * (‖q c‖ * K s)) * (M * W s) :=
        mul_le_mul_of_nonneg_left (hq s ⟨hs.1.le, (hinside hs).2.le⟩)
          (mul_nonneg (sub_nonneg.mpr hst) (mul_nonneg (norm_nonneg _) hk))
      _ = _ := by ring
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D hcp cF dF
  have hends : F c ≤ F 0 := by
    apply sub_nonpos.mp
    rw [(div_eq_iff (sub_ne_zero.mpr hcp.ne')).mp he.symm]
    exact mul_nonpos_of_nonpos_of_nonneg (hD s hs) (sub_nonneg.mpr hc.1)
  have hself : L (q c) = ‖q c‖ ^ 2 := by
    change ⟪q c, q c⟫ = _
    simp only [real_inner_self_eq_norm_sq]
  have hzero : ‖q c‖ ^ 2 - (‖q c‖ * M) * W c = 0 := by
    rw [mul_assoc, ← hqc, pow_two, sub_self]
  have hend : 0 ≤ L (q 0 + c • u 0) - ‖q c‖ * M := by
    simpa only [F, z, sub_self, zero_smul, add_zero, sub_zero, w0, mul_one,
      hself, hzero] using hends
  have hball : ‖q 0 + c • u 0‖ ≤ C := calc
    ‖q 0 + c • u 0‖ ≤ ‖q 0‖ + ‖c • u 0‖ := norm_add_le _ _
    _ = ‖q 0‖ + c * ‖u 0‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    _ ≤ C := by
      dsimp [C]
      linarith only [mul_le_mul_of_nonneg_right hc.2 (norm_nonneg (u 0))]
  have hstart : L (q 0 + c • u 0) ≤ ‖q c‖ * C :=
    (real_inner_le_norm (q c) _).trans (mul_le_mul_of_nonneg_left hball (norm_nonneg _))
  by_contra! h
  exact (not_lt_of_ge ((sub_nonneg.mp hend).trans hstart)) (mul_lt_mul_of_pos_left h hnp)
```
