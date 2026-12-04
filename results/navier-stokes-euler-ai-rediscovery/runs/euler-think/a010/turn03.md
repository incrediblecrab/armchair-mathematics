```lean
open scoped RealInnerProductSpace

theorem projected_acceleration_power_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q u a : ℝ → E} {t T β : ℝ} (ht : 0 ≤ t) (hT : t < T) (hβ : 0 < β)
    (cq : ContinuousOn q (Icc 0 t)) (cu : ContinuousOn u (Icc 0 t))
    (dq : ∀ s ∈ Ioo 0 t, HasDerivAt q (u s) s)
    (du : ∀ s ∈ Ioo 0 t, HasDerivAt u (a s) s)
    (hp : ∀ c ∈ Icc 0 t,
      (∀ s ∈ Icc 0 c, ‖q s‖ / (T - s) ^ (-β) ≤ ‖q c‖ / (T - c) ^ (-β)) →
      ∀ s ∈ Ioo 0 c, ⟪q c, a s⟫ ≤
        ‖q c‖ * (β * (β + 1) / (T - s) ^ 2) * ‖q s‖) :
    ‖q t‖ ≤ max (‖q 0‖ / T ^ (-β)) (‖u 0‖ / (β * T ^ (-β - 1))) *
      (T - t) ^ (-β) := by
  let B := fun s : ℝ => (T - s) ^ (-β)
  let V := fun s : ℝ => β * (T - s) ^ (-β - 1)
  let K := fun s : ℝ => β * (β + 1) / (T - s) ^ 2
  have power (s e : ℝ) (hs : s < T) :
      HasDerivAt (fun y : ℝ => (T - y) ^ e) (-(e * (T - s) ^ (e - 1))) s := by
    have h₁ : HasDerivAt (fun y : ℝ => T - y) (-1) s := by
      first
      | exact (hasDerivAt_id s).const_sub T
      | simpa only [zero_sub] using
          (show HasDerivAt (fun y : ℝ => T - y) ((0 : ℝ) - 1) s from
            (hasDerivAt_const s T).sub (hasDerivAt_id s))
      | have hc : HasDerivAt (fun _ : ℝ => T) 0 s := hasDerivAt_const s T
        have hi : HasDerivAt (fun y : ℝ => y) 1 s := hasDerivAt_id s
        convert hc.sub hi using 1 <;> simp
    have h₂ : HasDerivAt (fun y : ℝ => y ^ e) (e * (T - s) ^ (e - 1)) (T - s) :=
      Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hs).ne')
    simpa [Function.comp_def] using h₂.comp s h₁
  have dB (s : ℝ) (hs : s < T) : HasDerivAt B (V s) s := by
    simpa only [B, V, neg_mul, neg_neg] using power s (-β) hs
  have dV (s : ℝ) (hs : s < T) : HasDerivAt V (K s * B s) s := by
    have he : (T - s) ^ (-β - 1 - 1) = (T - s) ^ (-β) / (T - s) ^ (2 : ℕ) := by
      rw [show -β - 1 - 1 = -β - ((2 : ℕ) : ℝ) by norm_num <;> ring,
        Real.rpow_sub (sub_pos.mpr hs), Real.rpow_natCast]
    convert (power s (-β - 1) hs).const_mul β using 1 <;>
      simp only [K, B, he] <;> ring
  have bpos {s : ℝ} (hs : s ∈ Icc 0 t) : 0 < B s :=
    Real.rpow_pos_of_pos (sub_pos.mpr (hs.2.trans_lt hT)) _
  have cB : ContinuousOn B (Icc 0 t) :=
    fun s hs => (dB s (hs.2.trans_lt hT)).continuousAt.continuousWithinAt
  have cV : ContinuousOn V (Icc 0 t) :=
    fun s hs => (dV s (hs.2.trans_lt hT)).continuousAt.continuousWithinAt
  let R := fun s : ℝ => ‖q s‖ / B s
  have cR : ContinuousOn R (Icc 0 t) := cq.norm.div cB (fun _ hs => (bpos hs).ne')
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hend : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ cR
  let M := R c
  have peak (s : ℝ) (hs : s ∈ Icc 0 t) : R s ≤ M := by
    first
    | exact hmax hs
    | exact hmax s hs
    | exact (isMaxOn_iff.mp hmax) s hs
    | exact (isMaxOn_iff.mp hmax) hs
  have bound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖q s‖ ≤ M * B s :=
    (div_le_iff₀ (bpos hs)).mp (peak s hs)
  have hMc : M * B c = ‖q c‖ := div_mul_cancel₀ _ (bpos hc).ne'
  suffices h : M ≤ max (‖q 0‖ / B 0) (‖u 0‖ / V 0) by
    simpa only [B, V, sub_zero] using
      (bound t hend).trans (mul_le_mul_of_nonneg_right h (bpos hend).le)
  apply le_of_not_gt
  intro hgt
  have hq := (le_max_left _ _).trans_lt hgt
  have hu := (le_max_right _ _).trans_lt hgt
  have hMpos := (div_nonneg (norm_nonneg (q 0)) (bpos hz).le).trans_lt hq
  have hn : 0 < ‖q c‖ := hMc ▸ mul_pos hMpos (bpos hc)
  have vpos : 0 < V 0 :=
    mul_pos hβ (Real.rpow_pos_of_pos (sub_pos.mpr (ht.trans_lt hT)) _)
  have hq₀ := (div_lt_iff₀ (bpos hz)).mp hq
  have hu₀ := (div_lt_iff₀ vpos).mp hu
  have subI : Icc 0 c ⊆ Icc 0 t := Icc_subset_Icc le_rfl hc.2
  have subJ {s : ℝ} (hs : s ∈ Ioo 0 c) : s ∈ Ioo 0 t :=
    ⟨hs.1, hs.2.trans_le hc.2⟩
  have pressure := hp c hc (fun s hs => peak s (subI hs))
  let L : E →L[ℝ] ℝ := innerSL ℝ (q c)
  have proj (w : E) : L w ≤ ‖q c‖ * ‖w‖ := real_inner_le_norm _ _
  let G := fun s : ℝ => M * ‖q c‖ * B s - L (q s)
  let D := fun s : ℝ => M * ‖q c‖ * V s - L (u s)
  have increasing {F : ℝ → ℝ} (cf : ContinuousOn F (Icc 0 c))
      (df : ∀ s ∈ Ioo 0 c, ∃ d : ℝ, HasDerivAt F d s ∧ 0 ≤ d) :
      MonotoneOn F (Icc 0 c) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · have inside {s : ℝ} (hs : s ∈ Ioo x y) : s ∈ Ioo 0 c :=
        ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩
      obtain ⟨z, hz', he⟩ := exists_deriv_eq_slope F hxy
        (cf.mono (Icc_subset_Icc hx.1 hy.2)) (fun s hs => by
          obtain ⟨_, hd, _⟩ := df s (inside hs)
          exact hd.differentiableAt.differentiableWithinAt)
      obtain ⟨d, hd, hd₀⟩ := df z (inside hz')
      rw [hd.deriv] at he
      apply sub_nonneg.mp
      rw [(div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp he.symm]
      exact mul_nonneg hd₀ (sub_nonneg.mpr hxy.le)
  have ccoef : ContinuousOn (fun _ : ℝ => M * ‖q c‖) (Icc 0 c) := continuousOn_const
  have Dinc : MonotoneOn D (Icc 0 c) := by
    have cd : ContinuousOn D (Icc 0 c) :=
      (ccoef.mul (cV.mono subI)).sub (L.continuous.comp_continuousOn (cu.mono subI))
    refine increasing cd ?_
    intro s hs
    have hi := subJ hs
    refine ⟨M * ‖q c‖ * (K s * B s) - L (a s), ?_, sub_nonneg.mpr ?_⟩
    · exact ((dV s (hi.2.trans hT)).const_mul (M * ‖q c‖)).sub
        (L.hasFDerivAt.comp_hasDerivAt s (du s hi))
    · have hk : 0 ≤ K s := by dsimp [K]; positivity
      calc
        L (a s) ≤ ‖q c‖ * K s * ‖q s‖ := pressure s hs
        _ ≤ ‖q c‖ * K s * (M * B s) :=
          mul_le_mul_of_nonneg_left (bound s ⟨hi.1.le, hi.2.le⟩) (mul_nonneg hn.le hk)
        _ = _ := by ring
  have D₀ : 0 ≤ D 0 := by
    apply sub_nonneg.mpr
    calc
      L (u 0) ≤ ‖q c‖ * ‖u 0‖ := proj _
      _ ≤ ‖q c‖ * (M * V 0) := mul_le_mul_of_nonneg_left hu₀.le hn.le
      _ = _ := by ring
  have Ginc : MonotoneOn G (Icc 0 c) := by
    have cg : ContinuousOn G (Icc 0 c) :=
      (ccoef.mul (cB.mono subI)).sub (L.continuous.comp_continuousOn (cq.mono subI))
    refine increasing cg ?_
    intro s hs
    have hi := subJ hs
    refine ⟨D s, ?_, D₀.trans (Dinc ⟨le_rfl, hc.1⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le)⟩
    exact ((dB s (hi.2.trans hT)).const_mul (M * ‖q c‖)).sub
      (L.hasFDerivAt.comp_hasDerivAt s (dq s hi))
  have G₀ : 0 < G 0 := by
    apply sub_pos.mpr
    calc
      L (q 0) ≤ ‖q c‖ * ‖q 0‖ := proj _
      _ < ‖q c‖ * (M * B 0) := mul_lt_mul_of_pos_left hq₀ hn
      _ = _ := by ring
  have hgc := G₀.trans_le (Ginc ⟨le_rfl, hc.1⟩ ⟨hc.1, le_rfl⟩ hc.1)
  change 0 < M * ‖q c‖ * B c - ⟪q c, q c⟫ at hgc
  rw [real_inner_self_eq_norm_sq, mul_right_comm M ‖q c‖ (B c), hMc] at hgc
  nlinarith only [hgc]
```
