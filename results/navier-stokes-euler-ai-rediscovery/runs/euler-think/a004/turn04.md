```lean
section

open Set Filter MeasureTheory Metric
open scoped Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private noncomputable def slabFluxTrace : (E₃ →L[ℝ] E₃) →L[ℝ] ℝ :=
  (show (E₃ →L[ℝ] E₃) →ₗ[ℝ] ℝ from
    { toFun := fun A => LinearMap.trace ℝ E₃ A.toLinearMap
      map_add' := fun A B => (LinearMap.trace ℝ E₃).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun c A => (LinearMap.trace ℝ E₃).map_smul c A.toLinearMap
    }).toContinuousLinearMap

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem slabFlux_commute
    {J : E₃ → ℝ → E₃} {T : ℝ} (hT : 0 ≤ T)
    (hJ : ContinuousOn (Function.uncurry J) (univ ×ˢ Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun y => J y t))
    (hD : ContinuousOn
      (fun z : E₃ × ℝ => fderiv ℝ (fun y => J y z.2) z.1)
      (univ ×ˢ Icc 0 T)) (x : E₃) :
    divR (fun y => ∫ t in (0 : ℝ)..T, J y t) x =
      ∫ t in (0 : ℝ)..T, divR (fun y => J y t) x := by
  letI : CompleteSpace (E₃ →L[ℝ] E₃) := inferInstance
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let D : E₃ → ℝ → (E₃ →L[ℝ] E₃) :=
    fun y t => fderiv ℝ (fun z => J z t) y
  have hDc : ContinuousOn (fun z : E₃ × ℝ => D z.1 z.2)
      (univ ×ˢ Icc 0 T) := hD
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] {f : E₃ × ℝ → F}
      (hf : ContinuousOn f (univ ×ˢ Icc 0 T)) (y : E₃) :
      Integrable (fun t => f (y, t)) μ := by
    have hi : IntervalIntegrable (fun t => f (y, t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      have hg : Continuous (fun t : ℝ => (y, t)) := by fun_prop
      exact hf.comp hg.continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
    exact hi.1
  have hJi (y : E₃) : Integrable (J y) μ := slice hJ y
  have hDi (y : E₃) : Integrable (D y) μ := slice hDc y
  have hk : IsCompact (closedBall x 1 ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (hDc.mono (by intro z hz; exact ⟨mem_univ _, hz.2⟩))
  have hci : Integrable (fun _ : ℝ => C) μ :=
    slice (f := fun _ => C) continuousOn_const x
  have htμ : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ t ∂μ, ∀ y ∈ ball x 1, ‖D y t‖ ≤ C := by
    filter_upwards [htμ] with t ht
    intro y hy
    exact hC (y, t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩
  have hdμ : ∀ᵐ t ∂μ, ∀ y ∈ ball x 1,
      HasFDerivAt (fun z => J z t) (D y t) y := by
    filter_upwards [htμ] with t ht
    intro y _
    exact ((hd t ⟨ht.1.le, ht.2⟩) y).hasFDerivAt
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (J y) μ :=
    Eventually.of_forall fun y => (hJi y).aestronglyMeasurable
  have hF : HasFDerivAt (fun y => ∫ t, J y t ∂μ)
      (∫ t, D x t ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (ball_mem_nhds x one_pos) hm (hJi x) (hDi x).aestronglyMeasurable hb hci hdμ
  simp only [intervalIntegral.integral_of_le hT]
  change slabFluxTrace (fderiv ℝ (fun y => ∫ t, J y t ∂μ) x) =
    ∫ t, slabFluxTrace (D x t) ∂μ
  rw [hF.fderiv]
  exact (slabFluxTrace.integral_comp_comm (hDi x)).symm

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem slabFlux_spatial
    {J : E₃ → ℝ → E₃} {T : ℝ}
    (hJ : ContDiffOn ℝ 1 (Function.uncurry J) (univ ×ˢ Ici 0)) :
    (∀ t ∈ Icc 0 T, Differentiable ℝ (fun y => J y t)) ∧
      ContinuousOn (fun z : E₃ × ℝ => fderiv ℝ (fun y => J y z.2) z.1)
        (univ ×ˢ Icc 0 T) := by
  let S : Set (E₃ × ℝ) := univ ×ˢ Ici 0
  change ContDiffOn ℝ 1 (Function.uncurry J) S at hJ
  have hU : UniqueDiffOn ℝ S := by
    first
    | exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))
    | dsimp [S]; exact?
  let L : E₃ →L[ℝ] E₃ × ℝ := (ContinuousLinearMap.id ℝ E₃).prod 0
  have hs (y : E₃) (t : ℝ) (ht : 0 ≤ t) :
      HasFDerivAt (fun z => J z t)
        ((fderivWithin ℝ (Function.uncurry J) S (y,t)).comp L) y := by
    have hi : HasFDerivAt (fun z : E₃ => (z,t)) L y := by
      first
      | exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _)
      | exact (hasFDerivAt_id y).prod (hasFDerivAt_const _ _)
    have hm : MapsTo (fun z : E₃ => (z,t)) univ S :=
      fun z _ => ⟨mem_univ _, ht⟩
    have ho := (hJ.differentiableOn (by decide) (y,t) (hm (mem_univ y))).hasFDerivWithinAt
    have hc := ho.comp y hi.hasFDerivWithinAt hm
    exact hc.hasFDerivAt (by simp)
  have hFD : ContinuousOn (fderivWithin ℝ (Function.uncurry J) S) S := by
    first
    | exact hJ.continuousOn_fderivWithin hU (by decide)
    | exact hJ.continuousOn_fderivWithin (by decide) hU
  have hCL : ContinuousOn
      (fun z => (fderivWithin ℝ (Function.uncurry J) S z).comp L) S := by
    first
    | exact hFD.clm_comp continuousOn_const
    | fun_prop
  have hsub : univ ×ˢ Icc (0 : ℝ) T ⊆ S := fun z hz => ⟨mem_univ _, hz.2.1⟩
  refine ⟨fun t ht y => (hs y t ht.1).differentiableAt, ?_⟩
  exact (hCL.mono hsub).congr (fun z hz => (hs z.1 z.2 hz.2.1).fderiv)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem slabFlux_div_continuous
    {J : E₃ → ℝ → E₃} {T : ℝ}
    (hD : ContinuousOn
      (fun z : E₃ × ℝ => fderiv ℝ (fun y => J y z.2) z.1)
      (univ ×ˢ Icc 0 T)) (x : E₃) :
    ContinuousOn (fun t => divR (fun y => J y t) x) (Icc 0 T) := by
  let D : E₃ × ℝ → (E₃ →L[ℝ] E₃) :=
    fun z => fderiv ℝ (fun y => J y z.2) z.1
  let i : ℝ → E₃ × ℝ := fun t => (x,t)
  have hi : Continuous i := by dsimp [i]; fun_prop
  have hm : MapsTo i (Icc 0 T) (univ ×ˢ Icc 0 T) :=
    fun t ht => ⟨mem_univ _, ht⟩
  have hD' : ContinuousOn D (univ ×ˢ Icc 0 T) := hD
  have hslice : ContinuousOn (D ∘ i) (Icc 0 T) :=
    hD'.comp hi.continuousOn hm
  have htr := slabFluxTrace.continuous.comp_continuousOn hslice
  exact htr

private theorem slabFlux_endpoint
    {e d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (he : DifferentiableOn ℝ e (Ici 0)) (hc : ContinuousOn d (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, derivWithin e (Ici 0) t + d t = 0) :
    (∫ t in (0 : ℝ)..T, d t) = e 0 - e T := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt e (-d t) (Ici 0) t := by
    have hval : derivWithin e (Ici 0) t = -d t := by linarith only [hb t ht]
    rw [← hval]
    exact (he t ht.1).hasDerivWithinAt
  have hec : ContinuousOn e (Icc 0 T) := he.continuousOn.mono (fun t ht => ht.1)
  have hi : IntervalIntegrable (fun t => -d t) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hc.neg
  have hf : (∫ t in (0 : ℝ)..T, -d t) = e T - e 0 := by
    first
    | apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hec _ hi
      intro t ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Ici_mem_nhds ht.1)
    | apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hec _ hi
      intro t ht
      have h₀ : 0 ≤ t := by first | exact ht.1 | exact ht.1.le
      have h₁ : t ≤ T := by first | exact ht.2 | exact ht.2.le
      apply (hd t ⟨h₀, h₁⟩).mono
      intro s hs
      first | exact h₀.trans hs.le | exact h₀.trans hs
  rw [intervalIntegral.integral_neg] at hf
  linarith only [hf]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem EulerGlobalSol.integrated_flux_divergence_of_local_balance
    {u₀ : E₃ → E₃} {v : E₃ → ℝ → E₃} {p : E₃ → ℝ → ℝ}
    (h : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 ≤ T) (x : E₃)
    (hbalance : ∀ t ∈ Icc 0 T,
      derivWithin (fun s => ‖v x s‖ ^ 2) (Ici 0) t +
        divR (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x = 0) :
    divR (fun y => ∫ t in (0 : ℝ)..T, (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x =
      ‖u₀ x‖ ^ 2 - ‖v x T‖ ^ 2 := by
  let J : E₃ → ℝ → E₃ := fun y t => (‖v y t‖ ^ 2 + 2 * p y t) • v y t
  let S : Set (E₃ × ℝ) := univ ×ˢ Ici 0
  have hv : ContDiffOn ℝ 1 (fun z : E₃ × ℝ => v z.1 z.2) S :=
    h.v_smooth.of_le (by simp)
  have hp : ContDiffOn ℝ 1 (fun z : E₃ × ℝ => p z.1 z.2) S :=
    h.p_smooth.of_le (by simp)
  have he : ContDiffOn ℝ 1 (fun z : E₃ × ℝ => ‖v z.1 z.2‖ ^ 2) S := by
    first
    | exact hv.norm_sq
    | simpa only [real_inner_self_eq_norm_sq] using (hv.inner ℝ hv)
    | fun_prop
  have hJ : ContDiffOn ℝ 1 (Function.uncurry J) S :=
    (he.add (contDiffOn_const.mul hp)).smul hv
  obtain ⟨hd,hD⟩ := slabFlux_spatial (J := J) (T := T) hJ
  have hsub : univ ×ˢ Icc (0 : ℝ) T ⊆ S := fun z hz => ⟨mem_univ _, hz.2.1⟩
  have hcomm := slabFlux_commute (J := J) hT (hJ.continuousOn.mono hsub) hd hD x
  have htime : ContDiffOn ℝ 1 (fun t : ℝ => (x,t)) (Ici 0) := by fun_prop
  have het : DifferentiableOn ℝ (fun s => ‖v x s‖ ^ 2) (Ici 0) :=
    (he.comp htime (fun t ht => ⟨mem_univ _, ht⟩)).differentiableOn (by decide)
  have hdc := slabFlux_div_continuous (J := J) (T := T) hD x
  change divR (fun y => ∫ t in (0 : ℝ)..T, J y t) x = _
  calc
    _ = ∫ t in (0 : ℝ)..T, divR (fun y => J y t) x := hcomm
    _ = ‖v x 0‖ ^ 2 - ‖v x T‖ ^ 2 :=
      slabFlux_endpoint (e := fun t => ‖v x t‖ ^ 2) (d := fun t => divR (fun y => J y t) x)
        hT het hdc hbalance
    _ = _ := by rw [h.init x]

end
```
