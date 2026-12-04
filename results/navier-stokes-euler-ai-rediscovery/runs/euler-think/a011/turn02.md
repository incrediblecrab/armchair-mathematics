```lean
theorem material_loop_circulation
    {u₀ : CircleCascade.X → CircleCascade.X}
    {v : CircleCascade.X → ℝ → CircleCascade.X} {p : CircleCascade.X → ℝ → ℝ}
    (sol : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 < T)
    (γ J : ℝ → ℝ → CircleCascade.X)
    (cγ : ContinuousOn (Function.uncurry γ) (Icc (0 : ℝ) 1 ×ˢ Icc 0 T))
    (cJ : ContinuousOn (Function.uncurry J) (Icc (0 : ℝ) 1 ×ˢ Icc 0 T))
    (closed : ∀ t ∈ Icc 0 T, γ 0 t = γ 1 t)
    (tangent : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun a => γ a t) (J s t) s)
    (particle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (γ s) (v (γ s t) t) t)
    (stretch : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (J s) (fderiv ℝ (v · t) (γ s t) (J s t)) t)
    (cwork : ContinuousOn (fun z : ℝ × ℝ =>
      inner ℝ (-gradient (p · z.2) (γ z.1 z.2)) (J z.1 z.2) +
      inner ℝ (v (γ z.1 z.2) z.2)
        (fderiv ℝ (v · z.2) (γ z.1 z.2) (J z.1 z.2)))
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) :
    (∫ s in (0 : ℝ)..1, inner ℝ (v (γ s T) T) (J s T)) =
      ∫ s in (0 : ℝ)..1, inner ℝ (u₀ (γ s 0)) (J s 0) := by
  let R := Icc (0 : ℝ) 1 ×ˢ Icc 0 T
  let W := fun s t => v (γ s t) t
  let L := fun s t => inner ℝ (W s t) (J s t)
  let B := fun s t => inner ℝ (W s t) (W s t) / 2 - p (γ s t) t
  let D := fun s t => inner ℝ (-gradient (p · t) (γ s t)) (J s t) +
    inner ℝ (W s t) (fderiv ℝ (v · t) (γ s t) (J s t))
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have cD : ContinuousOn (Function.uncurry D) R := cwork
  have cW : ContinuousOn (Function.uncurry W) R :=
    sol.v_smooth.continuousOn.comp (cγ.prodMk continuous_snd.continuousOn)
      (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have cL : ContinuousOn (Function.uncurry L) R :=
    continuous_inner.comp_continuousOn (cW.prodMk cJ)
  have row {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) R)
      {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun s => f s t) (Icc 0 1) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, ht⟩)
  have col {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) R)
      {s : ℝ} (hs : s ∈ Icc 0 1) : ContinuousOn (f s) (Icc 0 T) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs, ht⟩)
  have innerD {f g : ℝ → CircleCascade.X} {df dg : CircleCascade.X} {s : ℝ}
      (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
      HasDerivAt (fun a => inner ℝ (f a) (g a))
        (inner ℝ df (g s) + inner ℝ (f s) dg) s := by
    first
    | simpa only [add_comm, real_inner_comm] using hf.inner ℝ hg
    | simpa only [add_comm, real_inner_comm] using hf.inner hg
  have dt (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (L s) (D s t) t :=
    innerD (CircleCascade.material_acceleration sol ht.1 (particle s hs t ht))
      (stretch s hs t ht)
  have slice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {g : CircleCascade.X → ℝ → Y}
      (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ Ici 0))
      (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => g x t) := by
    have hm : MapsTo (fun x : CircleCascade.X => (x, t)) univ (univ ×ˢ Ici 0) :=
      fun _ _ => ⟨mem_univ _, ht⟩
    exact contDiffOn_univ.mp (hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm)
  have ds (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun a => B a t) (D s t) s := by
    have hv : DifferentiableAt ℝ (v · t) (γ s t) :=
      (slice (g := v) sol.v_smooth t ht.1).differentiable (by simp) _
    have hp : DifferentiableAt ℝ (p · t) (γ s t) :=
      (slice (g := p) sol.p_smooth t ht.1).differentiable (by simp) _
    have hdv : HasFDerivAt (fun y : CircleCascade.X => v y t)
        (fderiv ℝ (fun y : CircleCascade.X => v y t) (γ s t)) (γ s t) :=
      hv.hasFDerivAt
    have hw : HasDerivAt (fun a => W a t)
        (fderiv ℝ (v · t) (γ s t) (J s t)) s := by
      have hh := hdv.comp_hasDerivAt s (tangent s hs t ht)
      simpa only [Function.comp_def, W] using hh
    have hpr : HasDerivAt (fun a => p (γ a t) t)
        (inner ℝ (gradient (p · t) (γ s t)) (J s t)) s := by
      have hh := hp.hasGradientAt.hasFDerivAt.comp_hasDerivAt s (tangent s hs t ht)
      first
      | exact hh
      | simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hh
    convert ((innerD hw hw).div_const 2).sub hpr using 1 <;>
      dsimp [B, D, W] <;> simp only [inner_neg_left, real_inner_comm] <;> ring
  have vertical (s : ℝ) (hs : s ∈ Icc 0 1) :
      (∫ t in 0..T, D s t) = L s T - L s 0 := by
    have hi : IntervalIntegrable (D s) volume 0 T :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT.le] using col cD hs)
    have hc := col cL hs
    have hd := dt s hs
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hc hd hi
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hc
        (fun t ht => (hd t ht).hasDerivWithinAt) hi
  have horizontal (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..1, D s t) = 0 := by
    have hi : IntervalIntegrable (fun s => D s t) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le h01] using row cD ht)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s => B s t) (f' := fun s => D s t)
      (fun s hs => ds s (by simpa only [uIcc_of_le h01] using hs) t ht) hi
    simpa only [B, W, closed t ht, sub_self] using he
  have hcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hlarge : IntegrableOn (Function.uncurry D) R (volume.prod volume) := by
    first
    | exact cD.integrableOn_compact hcompact
    | exact hcompact.integrableOn_of_continuousOn cD
  have hsmall : IntegrableOn (Function.uncurry D) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 T)
      (volume.prod volume) :=
    hlarge.mono_set (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have hiD : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 T))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, measurableSet_Ioc] using hsmall
  have swap : (∫ s in (0 : ℝ)..1, ∫ t in 0..T, D s t) =
      ∫ t in 0..T, ∫ s in (0 : ℝ)..1, D s t := by
    simp only [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le hT.le]
    exact integral_integral_swap hiD
  have hz : (∫ s in (0 : ℝ)..1, (L s T - L s 0)) = 0 := calc
    _ = ∫ s in (0 : ℝ)..1, ∫ t in 0..T, D s t :=
      intervalIntegral.integral_congr (fun s hs =>
        (vertical s (by simpa only [uIcc_of_le h01] using hs)).symm)
    _ = ∫ t in 0..T, ∫ s in (0 : ℝ)..1, D s t := swap
    _ = ∫ _t in 0..T, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun t ht =>
        horizontal t (by simpa only [uIcc_of_le hT.le] using ht))
    _ = 0 := by simp
  have li (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => L s t) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le h01] using row cL ht)
  rw [intervalIntegral.integral_sub (li T ⟨hT.le, le_rfl⟩) (li 0 ⟨le_rfl, hT.le⟩)] at hz
  simpa only [L, W, sol.init] using sub_eq_zero.mp hz
```
