```lean
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Interval Laplacian
private abbrev RadE := EuclideanSpace ℝ (Fin 3)
private abbrev RadDom : Set (RadE × ℝ) := univ ×ˢ Ici 0

private theorem rad_ud : UniqueDiffOn ℝ RadDom :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem rad_slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x : RadE => g (x,t)) := by
  have hm : MapsTo (fun x : RadE => (x,t)) univ RadDom := fun x _ => ⟨mem_univ _, ht⟩
  have hmap : ContDiffOn ℝ ∞ (fun x : RadE => (x,t)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact contDiffOn_univ.mp (hg.comp hmap hm)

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
  have hr : IsRCLikeNormedField ℝ := by exact?
  exact (hq.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness, hr])) a b

noncomputable def momentumRad (nu : ℝ) (f v : RadE → ℝ → RadE) (x : RadE) (t : ℝ) : RadE :=
  nu • Δ (v · t) x + f x t - (derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t))

theorem sol_momentum_eq {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t) :
    (momentumRad nu f v · t) = gradient (p · t) := by
  funext x
  unfold momentumRad
  rw [H.equation x t ht]
  abel

theorem sol_momentum_symmetric {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t) (y a b : RadE) :
    inner ℝ (fderiv ℝ (momentumRad nu f v · t) y a) b =
      inner ℝ (fderiv ℝ (momentumRad nu f v · t) y b) a := by
  rw [sol_momentum_eq H ht]
  exact radial_gradient_symmetric (rad_slice_smooth H.pressure_smooth ht) y a b

theorem radial_gauge_identity {R : RadE → RadE} {q : RadE → ℝ}
    (hc : Continuous R) (hg : ∀ x, HasGradientAt q (R x) x) (x : RadE) :
    (∫ s in (0:ℝ)..1, inner ℝ (R (s • x)) x) = q x - q 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => q (r • x)) (inner ℝ (R (s • x)) x) s := by
    have ha := ((hasGradientAt_iff_hasFDerivAt.mp (hg (s • x))).comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const x))
    simpa only [one_smul] using ha
  have hcont : Continuous (fun s : ℝ => inner ℝ (R (s • x)) x) :=
    (hc.comp (continuous_id.smul continuous_const)).inner continuous_const
  simpa only [one_smul, zero_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ => hd s) (hcont.intervalIntegrable 0 1)

private theorem rad_time_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) (x : RadE) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s => g (x,s)) (Ici 0) t = fderivWithin ℝ g RadDom (x,t) (0,1) := by
  have hv := (hg.differentiableOn (by simp) (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s : ℝ => (x,s)) (Ici 0) RadDom := fun s hs => ⟨mem_univ _, hs⟩
  have hd : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hv.comp_hasDerivWithinAt t hd.hasDerivWithinAt hm).derivWithin ((uniqueDiffOn_Ici 0) t ht)

private theorem rad_space_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) (x : RadE) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (fun y : RadE => g (y,t)) x =
      (fderivWithin ℝ g RadDom (x,t)).comp (ContinuousLinearMap.inl ℝ RadE ℝ) := by
  have hv := (hg.differentiableOn (by simp) (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hm : MapsTo (fun y : RadE => (y,t)) univ RadDom := fun y _ => ⟨mem_univ _, ht⟩
  have hd : HasFDerivAt (fun y : RadE => (y,t)) (ContinuousLinearMap.inl ℝ RadE ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (hasFDerivWithinAt_univ.mp (hv.comp x hd.hasFDerivWithinAt hm)).fderiv

theorem rad_time_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) :
    ContDiffOn ℝ ∞ (fun z : RadE × ℝ => derivWithin (fun s => g (z.1,s)) (Ici 0) z.2)
      RadDom := by
  have hJ : ContDiffOn ℝ ∞ (fderivWithin ℝ g RadDom) RadDom :=
    hg.fderivWithin rad_ud (by simp)
  exact (hJ.clm_apply (g := fun _ => ((0,1) : RadE × ℝ)) contDiffOn_const).congr
    (fun z hz => rad_time_eq hg z.1 hz.2)

theorem rad_space_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) :
    ContDiffOn ℝ ∞ (fun z : RadE × ℝ => fderiv ℝ (fun y : RadE => g (y,z.2)) z.1)
      RadDom := by
  have hJ : ContDiffOn ℝ ∞ (fderivWithin ℝ g RadDom) RadDom :=
    hg.fderivWithin rad_ud (by simp)
  have hL : ContDiffOn ℝ ∞ (fun _ : RadE × ℝ => ContinuousLinearMap.inl ℝ RadE ℝ) RadDom :=
    contDiffOn_const
  exact (hJ.clm_comp hL).congr (fun z hz => rad_space_eq hg z.1 hz.2)

#check laplacian_eq_sum
#check laplacian_eq_sum_orthonormalBasis
#check laplacian_eq_iteratedFDeriv
#check laplacian
#check laplacianWithin
#check iteratedFDeriv_two_apply
#check ContDiffOn.laplacianWithin
#check Continuous.inner
#check ContDiffOn.clm_apply
#check ContDiffOn.sum
#find (Δ (_ : RadE → RadE) _) = ∑ _ : Fin 3, _
#find IsRCLikeNormedField ℝ
```
