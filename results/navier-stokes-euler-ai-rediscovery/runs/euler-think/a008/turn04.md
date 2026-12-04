```lean
open scoped RealInnerProductSpace
open CircleCascade in
/-- If `b < 1`, the bound is integrable up to `T`. The critical coefficient
`b * (b + 1) = 2` at `b = 1` corresponds to growth like `1 / (T - t)`. -/
theorem material_chord_typeI_power_bound
    {q u a : ℝ → X} {b t T : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htT : t < T)
    (cq : ContinuousOn q (Icc 0 t)) (cu : ContinuousOn u (Icc 0 t))
    (dq : ∀ s ∈ Ioo 0 t, HasDerivAt q (u s) s)
    (du : ∀ s ∈ Ioo 0 t, HasDerivAt u (a s) s)
    (hpressure : ∀ c ∈ Icc 0 t, ∀ s ∈ Ioo 0 c,
      ⟪q c, a s⟫ ≤ ‖q c‖ * (b * (b + 1) / (T - s) ^ 2) * ‖q s‖) :
    ‖q t‖ ≤ (‖q 0‖ + t * ‖u 0‖) * (T / (T - t)) ^ b := by
  have hT : 0 < T := ht.trans_lt htT
  let K : ℝ → ℝ := fun s => b * (b + 1) / (T - s) ^ 2
  let W : ℝ → ℝ := fun s => Real.exp ((Real.log T - Real.log (T - s)) * b)
  let V : ℝ → ℝ := fun s => W s * (b / (T - s))
  have wp (s : ℝ) : 0 < W s := Real.exp_pos _
  have w0 : W 0 = 1 := by simp [W]
  have wt : W t = (T / (T - t)) ^ b := by
    rw [Real.rpow_def_of_pos (div_pos hT (sub_pos.mpr htT)),
      Real.log_div hT.ne' (sub_pos.mpr htT).ne']
  have db (s : ℝ) : HasDerivAt (fun y : ℝ => T - y) (-1) s := by
    simpa using (hasDerivAt_const s T).sub (hasDerivAt_id s)
  have dl (s : ℝ) (hs : s < T) :
      HasDerivAt (fun y => Real.log T - Real.log (T - y)) (1 / (T - s)) s := by
    convert (hasDerivAt_const s (Real.log T)).sub ((db s).log (sub_pos.mpr hs).ne')
      using 1 <;> first | rfl | ring
  have dw (s : ℝ) (hs : s < T) : HasDerivAt W (V s) s := by
    have hd : HasDerivAt (fun y => (Real.log T - Real.log (T - y)) * b)
        (1 / (T - s) * b) s := by
      convert (dl s hs).mul (hasDerivAt_const s b) using 1 <;> first | rfl | ring
    convert hd.exp using 1 <;> first | rfl | (dsimp only [V, W]; ring)
  have dv (s : ℝ) (hs : s < T) : HasDerivAt V (K s * W s) s := by
    have hn := (sub_pos.mpr hs).ne'
    convert (dw s hs).mul ((hasDerivAt_const s b).div (db s) hn) using 1 <;>
      first | rfl | (dsimp only [K, V]; field_simp [hn] <;> ring)
  have cw : ContinuousOn W (Icc 0 t) :=
    fun s hs => (dw s (hs.2.trans_lt htT)).continuousAt.continuousWithinAt
  have cv : ContinuousOn V (Icc 0 t) :=
    fun s hs => (dv s (hs.2.trans_lt htT)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) t).Nonempty from ⟨0, le_rfl, ht⟩)
    (cq.norm.div cw (fun s _ => (wp s).ne'))
  let M := ‖q c‖ / W c
  let C := ‖q 0‖ + t * ‖u 0‖
  have hq (s : ℝ) (hs : s ∈ Icc 0 t) : ‖q s‖ ≤ M * W s := by
    apply (div_le_iff₀ (wp s)).mp
    exact hmax hs
  have hqc : ‖q c‖ = M * W c :=
    (div_eq_iff (wp c).ne').mp (show ‖q c‖ / W c = M from rfl)
  suffices hMC : M ≤ C by
    rw [← wt]
    exact (hq t ⟨ht, le_rfl⟩).trans (mul_le_mul_of_nonneg_right hMC (wp t).le)
  by_cases hc0 : c = 0
  · change ‖q c‖ / W c ≤ C
    rw [hc0, w0, div_one]
    exact le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
  by_cases hn : ‖q c‖ = 0
  · have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
    simpa only [M, hn, zero_div] using hC
  have hcp : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
  have hnp : 0 < ‖q c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have hsub : Icc 0 c ⊆ Icc 0 t := fun _ hs => ⟨hs.1, hs.2.trans hc.2⟩
  have hi {s : ℝ} (hs : s ∈ Ioo 0 c) : s ∈ Ioo 0 t := ⟨hs.1, hs.2.trans_le hc.2⟩
  let z : ℝ → X := fun s => q s + (c - s) • u s
  let Z : ℝ → ℝ := fun s => W s + (c - s) * V s
  have cz : ContinuousOn z (Icc 0 c) :=
    (cq.mono hsub).add ((continuousOn_const.sub continuousOn_id).smul (cu.mono hsub))
  have cZ : ContinuousOn Z (Icc 0 c) :=
    (cw.mono hsub).add ((continuousOn_const.sub continuousOn_id).mul (cv.mono hsub))
  have dz (s : ℝ) (hs : s ∈ Ioo 0 c) : HasDerivAt z ((c - s) • a s) s := by
    convert (dq s (hi hs)).add
      (((hasDerivAt_const s c).sub (hasDerivAt_id s)).smul (du s (hi hs))) using 1
    all_goals first | rfl | simp
  have dZ (s : ℝ) (hs : s ∈ Ioo 0 c) : HasDerivAt Z ((c - s) * (K s * W s)) s := by
    have hst := (hi hs).2.trans htT
    convert (dw s hst).add
      (((hasDerivAt_const s c).sub (hasDerivAt_id s)).mul (dv s hst)) using 1
    all_goals first | rfl | (dsimp <;> ring) | ring
  let L : X →L[ℝ] ℝ := innerSL ℝ (q c)
  let F : ℝ → ℝ := fun s => L (z s) - (‖q c‖ * M) * Z s
  let D : ℝ → ℝ := fun s =>
    (c - s) * L (a s) - (‖q c‖ * M) * ((c - s) * (K s * W s))
  have cF : ContinuousOn F (Icc 0 c) :=
    (L.continuous.comp_continuousOn cz).sub (continuousOn_const.mul cZ)
  have dF (s : ℝ) (hs : s ∈ Ioo 0 c) : HasDerivAt F (D s) s := by
    have hL : HasDerivAt (fun y => L (z y)) (L ((c - s) • a s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (dz s hs)
    have hval : L ((c - s) • a s) = (c - s) * L (a s) := by simp [smul_eq_mul]
    rw [hval] at hL
    have hw : HasDerivAt (fun y => (‖q c‖ * M) * Z y)
        ((‖q c‖ * M) * ((c - s) * (K s * W s))) s := (dZ s hs).const_mul _
    exact hL.sub hw
  have hD (s : ℝ) (hs : s ∈ Ioo 0 c) : D s ≤ 0 := by
    have hk : 0 ≤ K s := div_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg _)
    have hp : L (a s) ≤ (‖q c‖ * M) * (K s * W s) := calc
      L (a s) ≤ ‖q c‖ * K s * ‖q s‖ := hpressure c hc s hs
      _ ≤ ‖q c‖ * K s * (M * W s) :=
        mul_le_mul_of_nonneg_left (hq s ⟨hs.1.le, (hi hs).2.le⟩)
          (mul_nonneg (norm_nonneg _) hk)
      _ = _ := by ring
    apply sub_nonpos.mpr
    calc
      (c - s) * L (a s) ≤ (c - s) * ((‖q c‖ * M) * (K s * W s)) :=
        mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2.le)
      _ = _ := by ring
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D hcp cF dF
  have hends : F c ≤ F 0 := by
    apply sub_nonpos.mp
    rw [(div_eq_iff (sub_ne_zero.mpr hcp.ne')).mp he.symm]
    exact mul_nonpos_of_nonpos_of_nonneg (hD s hs) (sub_nonneg.mpr hc.1)
  have hself : L (q c) = ‖q c‖ ^ 2 := by
    change ⟪q c, q c⟫ = _
    exact real_inner_self_eq_norm_sq _
  have hzero : ‖q c‖ ^ 2 - (‖q c‖ * M) * W c = 0 := by
    rw [mul_assoc, ← hqc, pow_two, sub_self]
  have hZc : Z c = W c := by simp [Z]
  have hend : 0 ≤ L (q 0 + c • u 0) - (‖q c‖ * M) * Z 0 := by
    simpa only [F, z, sub_self, zero_smul, add_zero, sub_zero, hZc, hself, hzero] using hends
  have hZ0 : 1 ≤ Z 0 := by
    have hv : 0 ≤ V 0 := mul_nonneg (wp 0).le (div_nonneg hb (by linarith))
    change 1 ≤ W 0 + (c - 0) * V 0
    rw [w0, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hc.1 hv)
  have hball : ‖q 0 + c • u 0‖ ≤ C := calc
    ‖q 0 + c • u 0‖ ≤ ‖q 0‖ + ‖c • u 0‖ := norm_add_le _ _
    _ = ‖q 0‖ + c * ‖u 0‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    _ ≤ C := by
      dsimp [C]
      linarith only [mul_le_mul_of_nonneg_right hc.2 (norm_nonneg (u 0))]
  have hm : 0 ≤ ‖q c‖ * M :=
    mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (wp c).le)
  have hle : ‖q c‖ * M ≤ ‖q c‖ * C := calc
    ‖q c‖ * M = (‖q c‖ * M) * 1 := (mul_one _).symm
    _ ≤ (‖q c‖ * M) * Z 0 := mul_le_mul_of_nonneg_left hZ0 hm
    _ ≤ L (q 0 + c • u 0) := sub_nonneg.mp hend
    _ ≤ ‖q c‖ * C :=
      (real_inner_le_norm (q c) _).trans (mul_le_mul_of_nonneg_left hball (norm_nonneg _))
  by_contra! h
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left h hnp)
```
