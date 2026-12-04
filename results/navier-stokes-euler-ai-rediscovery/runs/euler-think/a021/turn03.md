```lean
/-- Kelvin circulation on a closed material loop, including the initial time.
`J` is the loop tangent and `Z` its material time derivative. No symmetry of
the pressure, bound on vortex stretching, or decay of the pressure is used. -/
theorem EulerGlobalSol.material_loop_circulation
    {u₀ : HalvingAction.X → HalvingAction.X}
    {v : HalvingAction.X → ℝ → HalvingAction.X}
    {p : HalvingAction.X → ℝ → ℝ} (hs : EulerGlobalSol u₀ v p)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 < T)
    (Y J Z : ℝ → ℝ → HalvingAction.X)
    (cY : ContinuousOn (Function.uncurry Y) (Icc 0 S ×ˢ Icc 0 T))
    (cJ : ContinuousOn (Function.uncurry J) (Icc 0 S ×ˢ Icc 0 T))
    (cZ : ContinuousOn (Function.uncurry Z) (Icc 0 S ×ˢ Icc 0 T))
    (cforce : ContinuousOn
      (fun z : ℝ × ℝ => gradient (p · z.2) (Y z.1 z.2)) (Icc 0 S ×ˢ Icc 0 T))
    (path : ∀ q ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, HasDerivAt (Y q) (v (Y q t) t) t)
    (tangent : ∀ t ∈ Ioc 0 T, ∀ q ∈ Icc 0 S, HasDerivAt (Y · t) (J q t) q)
    (variation : ∀ q ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, HasDerivAt (J q) (Z q t) t)
    (velocity_tangent : ∀ t ∈ Ioc 0 T, ∀ q ∈ Icc 0 S,
      HasDerivAt (fun s => v (Y s t) t) (Z q t) q)
    (closed_loop : ∀ t ∈ Ioc 0 T, Y S t = Y 0 t) :
    (∫ q in 0..S, Inner.inner ℝ (v (Y q T) T) (J q T)) =
      ∫ q in 0..S, Inner.inner ℝ (u₀ (Y q 0)) (J q 0) := by
  let R : Set (ℝ × ℝ) := Icc 0 S ×ˢ Icc 0 T
  let W := fun q t => v (Y q t) t
  let F := fun q t => Inner.inner ℝ (W q t) (J q t)
  let D := fun q t => Inner.inner ℝ (-gradient (p · t) (Y q t)) (J q t) +
    Inner.inner ℝ (W q t) (Z q t)
  have cW : ContinuousOn (Function.uncurry W) R :=
    hs.v_smooth.continuousOn.comp (cY.prodMk continuous_snd.continuousOn)
      (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have cF : ContinuousOn (Function.uncurry F) R := cW.inner cJ
  have cD : ContinuousOn (Function.uncurry D) R :=
    (cforce.neg.inner cJ).add (cW.inner cZ)
  have cq {f : ℝ → ℝ → ℝ} (cf : ContinuousOn (Function.uncurry f) R)
      {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (f · t) (uIcc 0 S) := by
    rw [uIcc_of_le hS]
    exact cf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun q hq => ⟨hq, ht⟩)
  have ct {f : ℝ → ℝ → ℝ} (cf : ContinuousOn (Function.uncurry f) R)
      {q : ℝ} (hq : q ∈ Icc 0 S) : ContinuousOn (f q) (Icc 0 T) :=
    cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hq, ht⟩)
  have time_step (q : ℝ) (hq : q ∈ Icc 0 S) :
      (∫ t in 0..T, D q t) = F q T - F q 0 := by
    have di (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (F q) (D q t) t := by
      have dw : HasDerivAt (W q) (-gradient (p · t) (Y q t)) t :=
        CircleCascade.material_acceleration hs ht.1 (path q hq t ht)
      simpa only [F, D, add_comm] using HasDerivAt.inner ℝ dw (variation q hq t ht)
    have cd : ContinuousOn (D q) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact ct cD hq
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (ct cF hq) di cd.intervalIntegrable
  have pressure_slice (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => p x t) := by
    have ci : ContDiff ℝ ∞ (fun x : HalvingAction.X => (x, t)) :=
      contDiff_id.prodMk contDiff_const
    exact contDiffOn_univ.mp
      (hs.p_smooth.comp ci.contDiffOn (fun x _ => ⟨mem_univ _, ht⟩))
  have loop_step (t : ℝ) (ht : t ∈ Ioc 0 T) : (∫ q in 0..S, D q t) = 0 := by
    let B := fun q => Inner.inner ℝ (W q t) (W q t) / 2 - p (Y q t) t
    have hg (x w : HalvingAction.X) :
        Inner.inner ℝ (gradient (p · t) x) w = fderiv ℝ (p · t) x w := by
      first
      | simpa [gradient]
      | change ((InnerProductSpace.toDual ℝ HalvingAction.X)
          ((InnerProductSpace.toDual ℝ HalvingAction.X).symm (fderiv ℝ (p · t) x))) w = _
        rw [LinearIsometryEquiv.apply_symm_apply]
      | exact?
    have dB (q : ℝ) (hq : q ∈ uIcc 0 S) : HasDerivAt B (D q t) q := by
      rw [uIcc_of_le hS] at hq
      have dw : HasDerivAt (W · t) (Z q t) q := velocity_tangent t ht q hq
      have dp := (((pressure_slice t ht.1.le).differentiable (by simp))
        (Y q t)).hasFDerivAt.comp_hasDerivAt q (tangent t ht q hq)
      convert ((HasDerivAt.inner ℝ dw dw).div_const 2).sub dp using 1 <;> first
        | rfl
        | (simp only [D, inner_neg_left, hg, real_inner_comm (Z q t) (W q t)]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dB
      (cq cD ⟨ht.1.le, ht.2⟩).intervalIntegrable]
    simp only [B, W, closed_loop t ht, sub_self]
  have ip : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T))) := by
    have hm : (volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T)) =
        (volume.prod volume).restrict (Ioc 0 S ×ˢ Ioc 0 T) := by
      first | apply Measure.prod_restrict | symm; apply Measure.prod_restrict | exact?
    rw [hm]
    have ci : IntegrableOn (Function.uncurry D) R (volume.prod volume) :=
      cD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact ci.mono_set (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have balance : (∫ q in 0..S, F q T) - (∫ q in 0..S, F q 0) = 0 := by
    simp only [intervalIntegral.integral_of_le hS]
    rw [← integral_sub (cq cF ⟨hT.le, le_rfl⟩).intervalIntegrable.1
      (cq cF ⟨le_rfl, hT.le⟩).intervalIntegrable.1]
    calc
      _ = ∫ q in Ioc 0 S, ∫ t in Ioc 0 T, D q t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro q hq
        simpa only [intervalIntegral.integral_of_le hT.le] using
          (time_step q ⟨hq.1.le, hq.2⟩).symm
      _ = ∫ t in Ioc 0 T, ∫ q in Ioc 0 S, D q t := integral_integral_swap ip
      _ = ∫ _t in Ioc 0 T, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        simpa only [intervalIntegral.integral_of_le hS] using loop_step t ht
      _ = 0 := by simp
  simpa only [F, W, hs.init] using sub_eq_zero.mp balance
```
