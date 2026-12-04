```lean
open CircleCascade in
/-- A translating ball aimed at a resting particle forces a pressure-gradient
contrast somewhere before the ballistic arrival time. No symmetry or bound on
transverse velocity is needed. For `translating_core_datum 1 (1/4)`, take
`T = 1`, `r = 1/8`, labels initially at `b`, and the target initially at `e₀`.
The openness and avoidance hypotheses concern only the endpoint flow. -/
theorem EulerGlobalSol.translating_ball_pressure_sample
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {q : X → ℝ → X} {y : ℝ → X}
    (cq : ∀ b ∈ Metric.closedBall (0 : X) r, ContinuousOn (q b) (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T))
    (hq : ∀ b ∈ Metric.closedBall (0 : X) r, ∀ t ∈ Ioo 0 T,
      HasDerivAt (q b) (v (q b t) t) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (v (y t) t) t)
    (ballistic : ∀ b ∈ Metric.closedBall (0 : X) r,
      q b 0 - y 0 + T • (u₀ (q b 0) - u₀ (y 0)) = b)
    (cend : ContinuousOn (fun b => q b T) (Metric.closedBall (0 : X) r))
    (hopen : IsOpen ((fun b => q b T) '' Metric.ball (0 : X) r))
    (avoid : ∀ b ∈ Metric.closedBall (0 : X) r, q b T ≠ y T) :
    ∃ b ∈ Metric.closedBall (0 : X) r, ∃ t ∈ Ioo 0 T,
      r ≤ T ^ 2 * ‖gradient (p · t) (q b t) - gradient (p · t) (y t)‖ := by
  classical
  let B := Metric.closedBall (0 : X) r
  let F : X → X := fun b => q b T
  let D : X → X := fun b => F b - y T - b
  have far : ∃ b ∈ B, r ≤ 2 * ‖D b‖ := by
    by_contra h
    have small (b : X) (hb : b ∈ B) : 2 * ‖D b‖ < r :=
      lt_of_not_ge (fun he => h ⟨b, hb, he⟩)
    have hzero : (0 : X) ∈ B := by simp [B, hr.le]
    have hcenter : 2 * ‖F 0 - y T‖ < r := by simpa [D] using small 0 hzero
    have cd : ContinuousOn (fun b => ‖F b - y T‖) B :=
      (cend.sub continuousOn_const).norm
    obtain ⟨b, hb, hm⟩ := (isCompact_closedBall (0 : X) r).exists_isMinOn
      ⟨0, hzero⟩ cd
    have near (z : X) (hz : z ∈ B) : ‖F b - y T‖ ≤ ‖F z - y T‖ := by
      first | exact hm hz | exact hm z hz | exact (isMinOn_iff.mp hm) z hz
    have hnorm : ‖b‖ ≤ ‖F b - y T‖ + ‖D b‖ := by
      calc
        ‖b‖ = ‖(F b - y T) - D b‖ := congrArg norm (by dsimp only [D]; abel)
        _ ≤ _ := norm_sub_le _ _
    have hbi : b ∈ Metric.ball (0 : X) r := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hnorm, near 0 hzero, hcenter, small b hb]
    -- An interior nearest image point can be moved closer along the ray.
    let d := F b - y T
    let L : ℝ → X := fun s => y T + s • d
    have cL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL : L 1 = F b := by dsimp only [L, d]; rw [one_smul]; abel
    have ho : IsOpen (F '' Metric.ball (0 : X) r) := hopen
    have hn : L ⁻¹' (F '' Metric.ball (0 : X) r) ∈ nhds (1 : ℝ) := by
      apply (ho.preimage cL).mem_nhds
      change L 1 ∈ _
      rw [hL]
      exact ⟨b, hbi, rfl⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδε : δ < ε := calc
      δ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
    have hpos : 0 < 1 - δ := by
      have hh : δ ≤ 1 / 2 := min_le_right _ _
      linarith
    have hmem : 1 - δ ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδε
    have hit : L (1 - δ) ∈ F '' Metric.ball (0 : X) r := hsub hmem
    obtain ⟨z, hz, he⟩ := hit
    have hh := near z (Metric.ball_subset_closedBall hz)
    have hray : L (1 - δ) - y T = (1 - δ) • d := by dsimp only [L]; abel
    rw [he, hray, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hh
    change ‖d‖ ≤ (1 - δ) * ‖d‖ at hh
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (avoid b hb))
    nlinarith only [hh, mul_pos hδ hd]
  obtain ⟨b, hb, hbig⟩ := far
  let d := D b
  let Z : ℝ → X := fun t => q b t - y t
  let W : ℝ → X := fun t => v (q b t) t - v (y t) t
  let G : ℝ → X := fun t => gradient (p · t) (q b t) - gradient (p · t) (y t)
  let ell : X →L[ℝ] ℝ := innerSL ℝ d
  change r ≤ 2 * ‖d‖ at hbig
  have hd : 0 < ‖d‖ := by linarith only [hr, hbig]
  have hb' : Z 0 + T • W 0 = b := by
    simpa only [Z, W, hs.init] using ballistic b hb
  have hvec : Z T - (Z 0 + T • W 0) = d := by rw [hb']; rfl
  have hdisp : ell (Z T) - (ell (Z 0) + T * ell (W 0)) = ‖d‖ ^ 2 := calc
    _ = ell (Z T - (Z 0 + T • W 0)) := by simp
    _ = ell d := congrArg ell hvec
    _ = _ := by change inner ℝ d d = _; rw [real_inner_self_eq_norm_sq]
  -- Subtract a quadratic matching the endpoint discrepancy and apply Rolle twice.
  let A := ‖d‖ ^ 2 / T ^ 2
  have hA : A * T ^ 2 = ‖d‖ ^ 2 := by dsimp only [A]; field_simp [hT.ne']
  let f : ℝ → ℝ := fun t => ell (Z t) - ell (Z 0) - t * ell (W 0) - A * t ^ 2
  let w : ℝ → ℝ := fun t => ell (W t) - ell (W 0) - (2 * A) * t
  have cf : ContinuousOn f (Icc 0 T) :=
    (((ell.continuous.comp_continuousOn ((cq b hb).sub cy)).sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const)).sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f (w t) t := by
    have hz : HasDerivAt Z (W t) t := (hq b hb t ht).sub (hy t ht)
    have hl : HasDerivAt (fun s => ell (Z s)) (ell (W t)) t :=
      ell.hasFDerivAt.comp_hasDerivAt t hz
    convert ((hl.sub_const (ell (Z 0))).sub
      ((hasDerivAt_id t).mul_const (ell (W 0)))).sub
      (((hasDerivAt_id t).pow 2).const_mul A) using 1 <;> dsimp [f, w] <;> ring
  have f0 : f 0 = 0 := by simp [f]
  have fT : f T = 0 := by dsimp only [f]; rw [hA]; linarith only [hdisp]
  obtain ⟨s, hs', hsl⟩ := exists_hasDerivAt_eq_slope f w hT cf df
  have ws : w s = 0 := by simpa only [fT, f0, sub_self, zero_div] using hsl
  have w0 : w 0 = 0 := by simp [w]
  have cv (z : ℝ → X) (cz : ContinuousOn z (Icc 0 T)) :
      ContinuousOn (fun t => v (z t) t) (Icc 0 T) := by
    have cp : ContinuousOn (fun t => (z t, t)) (Icc 0 T) := cz.prodMk continuousOn_id
    have cm : MapsTo (fun t => (z t, t)) (Icc 0 T) (univ ×ˢ Ici 0) :=
      fun t ht => ⟨mem_univ _, ht.1⟩
    exact hs.v_smooth.continuousOn.comp cp cm
  have cw : ContinuousOn w (Icc 0 T) :=
    ((ell.continuous.comp_continuousOn ((cv (q b) (cq b hb)).sub (cv y cy))).sub
      continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  let acc : ℝ → ℝ := fun t => ell (-G t) - 2 * A
  have dw (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt w (acc t) t := by
    have hi : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hs'.2⟩
    have hw : HasDerivAt W (-G t) t := by
      have hh := (material_acceleration hs hi.1 (hq b hb t hi)).sub
        (material_acceleration hs hi.1 (hy t hi))
      convert hh using 1 <;> dsimp [G, W] <;> abel
    have hl : HasDerivAt (fun s => ell (W s)) (ell (-G t)) t :=
      ell.hasFDerivAt.comp_hasDerivAt t hw
    convert (hl.sub_const (ell (W 0))).sub ((hasDerivAt_id t).const_mul (2 * A))
      using 1 <;> dsimp [w, acc] <;> ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope w acc hs'.1
    (cw.mono (fun z hz => ⟨hz.1, hz.2.trans hs'.2.le⟩)) dw
  have hacc : acc t = 0 := by simpa only [ws, w0, sub_self, zero_div] using he
  have heq : ell (-G t) = 2 * A := sub_eq_zero.mp hacc
  have hcs : ell (-G t) ≤ ‖d‖ * ‖G t‖ := by
    change inner ℝ d (-G t) ≤ _
    simpa only [norm_neg] using real_inner_le_norm d (-G t)
  rw [heq] at hcs
  have hscale := mul_le_mul_of_nonneg_right hcs (sq_nonneg T)
  have hbound : 2 * ‖d‖ ≤ T ^ 2 * ‖G t‖ := by
    by_contra! hlt
    nlinarith only [hscale, hA, mul_lt_mul_of_pos_left hlt hd]
  exact ⟨b, hb, t, ⟨ht.1, ht.2.trans hs'.2⟩, hbig.trans hbound⟩
```
