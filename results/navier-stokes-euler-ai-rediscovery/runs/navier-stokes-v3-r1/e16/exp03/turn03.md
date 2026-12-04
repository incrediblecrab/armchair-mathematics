```lean
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Interval Laplacian
private abbrev RadE := EuclideanSpace ℝ (Fin 3)

private theorem radial_endpoint_derivative
    {R : RadE → RadE} (hR : ContDiff ℝ 1 R)
    (hs : ∀ y a b, inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a)
    (x h : RadE) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r * inner ℝ (R (r • x)) h)
      (inner ℝ (fderiv ℝ R (s • x) (s • h)) x + inner ℝ (R (s • x)) h) s := by
  have ha := ((hR.differentiable one_ne_zero (s • x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).smul_const x))
  have hb := (hasDerivAt_id s).mul (ha.inner ℝ (hasDerivAt_const s h))
  simpa [Pi.mul_def, Function.comp_def, real_inner_smul_left, hs (s • x) h x,
    add_comm] using hb

private theorem radial_integral_diff
    {G : RadE × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (x : RadE) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, G (y,s))
      (∫ s in (0:ℝ)..1, fderiv ℝ (fun y : RadE => G (y,s)) x) x ∧
    Continuous (fun s : ℝ => fderiv ℝ (fun y : RadE => G (y,s)) x) := by
  let L := ContinuousLinearMap.inl ℝ RadE ℝ
  have hp (y : RadE) (s : ℝ) : HasFDerivAt (fun z : RadE => (z,s)) L y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have hpart (y : RadE) (s : ℝ) :
      HasFDerivAt (fun z : RadE => G (z,s)) ((fderiv ℝ G (y,s)).comp L) y :=
    ((hG.differentiable one_ne_zero (y,s)).hasFDerivAt).comp y (hp y s)
  let D := fun z : RadE × ℝ => fderiv ℝ (fun y : RadE => G (y,z.2)) z.1
  have hD : Continuous D := by
    have he : D = fun z : RadE × ℝ => (fderiv ℝ G z).comp L :=
      funext fun z => (hpart z.1 z.2).fderiv
    rw [he]
    exact (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hDx (y : RadE) : Continuous (fun s : ℝ => D (y,s)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨?_, hDx x⟩
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => G (y,s)) (F' := fun y s => D (y,s))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x zero_lt_one)
  · exact Filter.Eventually.of_forall fun y =>
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hDx x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s hs y hy => hC (y,s) ⟨hy, ?_⟩
    rw [uIoc_of_le zero_le_one] at hs
    exact ⟨hs.1.le, hs.2⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun s _ y _ => (hpart y s).differentiableAt.hasFDerivAt

theorem radial_pressure_hasGradientAt
    {R : RadE → RadE} (hR : ContDiff ℝ 1 R)
    (hs : ∀ y a b, inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a)
    (x : RadE) :
    HasGradientAt (fun y : RadE => ∫ s in (0:ℝ)..1, inner ℝ (R (s • y)) y) (R x) x := by
  let G := fun z : RadE × ℝ => inner ℝ (R (z.2 • z.1)) z.1
  have hG : ContDiff ℝ 1 G := (hR.comp (contDiff_snd.smul contDiff_fst)).inner ℝ contDiff_fst
  obtain ⟨hi,hc⟩ := radial_integral_diff hG x
  let D := fun s : ℝ => fderiv ℝ (fun y : RadE => G (y,s)) x
  suffices he : (∫ s in (0:ℝ)..1, D s) = (toDual ℝ RadE) (R x) by
    exact hasGradientAt_iff_hasFDerivAt.mpr (he ▸ hi)
  ext h
  let ev := ContinuousLinearMap.apply ℝ ℝ h
  change ev (∫ s in (0:ℝ)..1, D s) = inner ℝ (R x) h
  rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
  have he (s : ℝ) : ev (D s) =
      inner ℝ (fderiv ℝ R (s • x) (s • h)) x + inner ℝ (R (s • x)) h := by
    let path := fun r : ℝ => x + r • h
    have ht : HasDerivAt path h 0 := by
      have hh := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const h)
      change HasDerivAt path (0 + (1:ℝ) • h) 0 at hh
      simpa only [zero_add, one_smul] using hh
    have hpath : path 0 = x := by simp [path]
    have hmap : ContDiff ℝ 1 (fun z : RadE => (z,s)) := contDiff_id.prodMk contDiff_const
    have hslice : DifferentiableAt ℝ (fun y : RadE => G (y,s)) x :=
      ((hG.comp hmap).differentiable one_ne_zero) x
    have ha := (show HasFDerivAt (fun y : RadE => G (y,s)) (D s) (path 0) by
      rw [hpath]; exact hslice.hasFDerivAt).comp_hasDerivAt 0 ht
    have hb := ((hR.differentiable one_ne_zero (s • path 0)).hasFDerivAt.comp_hasDerivAt 0
      (ht.const_smul s)).inner ℝ ht
    have hb' : HasDerivAt ((fun y : RadE => G (y,s)) ∘ path)
        (inner ℝ (R (s • path 0)) h + inner ℝ (fderiv ℝ R (s • path 0) (s • h)) (path 0)) 0 := hb
    simpa [ev, hpath, add_comm] using ha.unique hb'
  have hend (s : ℝ) : HasDerivAt (fun r : ℝ => r * inner ℝ (R (r • x)) h) (ev (D s)) s := by
    rw [he]
    exact radial_endpoint_derivative hR hs x h s
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ => hend s) ((ev.continuous.comp hc).intervalIntegrable 0 1)

theorem radial_gradient_symmetric {q : RadE → ℝ} (hq : ContDiff ℝ ∞ q) (y a b : RadE) :
    inner ℝ (fderiv ℝ (gradient q) y a) b = inner ℝ (fderiv ℝ (gradient q) y b) a := by
  let T : (RadE →L[ℝ] ℝ) →L[ℝ] RadE :=
    (toDual ℝ RadE).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq' : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by simp)
  have hG : HasFDerivAt (gradient q) (T.comp (fderiv ℝ (fderiv ℝ q) y)) y :=
    T.hasFDerivAt.comp y ((hq'.differentiable one_ne_zero y).hasFDerivAt)
  rw [hG.fderiv]
  change ((toDual ℝ RadE) ((toDual ℝ RadE).symm _)) b =
    ((toDual ℝ RadE) ((toDual ℝ RadE).symm _)) a
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (hq.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness])) a b

noncomputable def momentumRad (nu : ℝ) (f v : RadE → ℝ → RadE) (x : RadE) (t : ℝ) : RadE :=
  nu • Δ (v · t) x + f x t - (derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t))

theorem sol_momentum_symmetric {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t) (y a b : RadE) :
    inner ℝ (fderiv ℝ (momentumRad nu f v · t) y a) b =
      inner ℝ (fderiv ℝ (momentumRad nu f v · t) y b) a := by
  have he : (momentumRad nu f v · t) = gradient (p · t) := by
    funext x
    unfold momentumRad
    rw [H.equation x t ht]
    abel
  have hm : MapsTo (fun x : RadE => (x,t)) univ (univ ×ˢ Ici 0) := fun x _ => ⟨mem_univ _, ht⟩
  have hmap : ContDiffOn ℝ ∞ (fun x : RadE => (x,t)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.mp (H.pressure_smooth.comp hmap hm)
  rw [he]
  exact radial_gradient_symmetric hp y a b

#check ContDiff.fderiv_right
#check hasFDerivWithinAt_integral_of_dominated_of_fderiv_le
#check intervalIntegral.hasFDerivWithinAt_integral_of_dominated_of_fderiv_le
#check contDiffOn_succ_iff_fderivWithin
#check contDiffOn_infty
#check ContDiffWithinAt.exists_contDiffAt
#check ContDiffWithinAt.exists_contDiffOn
#check HasFDerivWithinAt.comp_hasDerivWithinAt
#check UniqueDiffOn.prod
#check uniqueDiffOn_Ici
#find ContDiffOn ℝ _ (fun x : RadE × ℝ => ∫ s in (0:ℝ)..1, (_ : (RadE × ℝ) → ℝ → ℝ) x s) _
#find ContDiff ℝ _ (fun x : RadE × ℝ => ∫ s : ℝ, (_ : (RadE × ℝ) → ℝ → ℝ) x s ∂_) 
```
