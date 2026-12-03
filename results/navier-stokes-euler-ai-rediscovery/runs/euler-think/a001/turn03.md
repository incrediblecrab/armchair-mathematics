```lean
open scoped RealInnerProductSpace Interval
open InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
theorem EulerGlobalSol.energy_defect
    {u₀ : V₃ → V₃} {v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : EulerGlobalSol u₀ v p) (T : ℝ) (hT : 0 ≤ T) :
    let D := fun x : V₃ => ∫ t in (0 : ℝ)..T,
      divR (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x
    Integrable D ∧ (∫ x : V₃, D x) =
      (∫ x : V₃, ‖u₀ x‖ ^ 2) - ∫ x : V₃, ‖v x T‖ ^ 2 := by
  classical
  let F := fun (x : V₃) (t : ℝ) =>
    divR (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x
  have htime (x : V₃) : ContDiffOn ℝ ∞ (v x ·) (Ici 0) := by
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (x, t)) := by fun_prop
    have hm : MapsTo (fun t : ℝ => (x, t)) (Ici 0) (univ ×ˢ Ici 0) :=
      fun t ht => ⟨mem_univ _, ht⟩
    exact h.v_smooth.comp hc.contDiffOn hm
  have hspace {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (f : V₃ → ℝ → W) (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici 0))
      (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (f · t) := by
    have hc : ContDiff ℝ ∞ (fun y : V₃ => (y, t)) := by fun_prop
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
      fun y _ => ⟨mem_univ _, ht⟩
    exact contDiffOn_univ.mp (hf.comp hc.contDiffOn hm)
  have hrank (l : V₃ →L[ℝ] ℝ) (w : V₃) :
      (l.smulRight w).trace ℝ V₃ = l w := by
    change LinearMap.trace ℝ V₃ (l.toLinearMap.smulRight w) = l w
    exact LinearMap.trace_smulRight _ _
  have htrace (c : ℝ) (A : V₃ →L[ℝ] V₃) (l : V₃ →L[ℝ] ℝ) (w : V₃) :
      (c • A + l.smulRight w).trace ℝ V₃ = c * A.trace ℝ V₃ + l w := by
    change LinearMap.trace ℝ V₃ (c • A.toLinearMap + (l.smulRight w).toLinearMap) = _
    rw [map_add, map_smul, hrank] <;> rfl
  have hbal (x : V₃) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => -(‖v x s‖ ^ 2)) (F x t) (Ici 0) t := by
    have hvx := (hspace v h.v_smooth t ht).differentiable (by decide) x
    have hpx := (hspace p h.p_smooth t ht).differentiable (by decide) x
    have hvt := (htime x).differentiableOn (by decide) t ht
    have hd : HasDerivWithinAt (fun s => ‖v x s‖ ^ 2)
        (2 * ⟪v x t, derivWithin (v x ·) (Ici 0) t⟫_ℝ) (Ici 0) t :=
      hvt.hasDerivWithinAt.norm_sq
    have hn : HasFDerivAt (fun z : V₃ => ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (v x t)) (v x t) := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq (v x t)).hasFDerivAt
    have hp2 : HasFDerivAt (fun y => 2 * p y t)
        ((2 : ℝ) • fderiv ℝ (p · t) x) x :=
      hpx.hasFDerivAt.const_smul (2 : ℝ)
    have hfd := (((hn.comp x hvx.hasFDerivAt).add hp2).smul hvx.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x = _ at hfd
    have hg : ⟪v x t, gradient (p · t) x⟫_ℝ = fderiv ℝ (p · t) x (v x t) := by
      rw [real_inner_comm]
      change (InnerProductSpace.toDual ℝ V₃ (gradient (p · t) x)) (v x t) = _
      simp [gradient]
    have he := congrArg (fun z : V₃ => ⟪v x t, z⟫_ℝ) (h.equation x t ht)
    simp only [inner_add_right, inner_neg_right, hg] at he
    have hdiv := h.incompressible x t ht
    unfold divR at hdiv
    have hF : F x t = -(2 * ⟪v x t, derivWithin (v x ·) (Ici 0) t⟫_ℝ) := by
      unfold F divR
      rw [hfd, htrace, hdiv, mul_zero, zero_add]
      change 2 * ⟪v x t, fderiv ℝ (v · t) x (v x t)⟫_ℝ +
        2 * fderiv ℝ (p · t) x (v x t) = _
      linarith
    rw [hF]
    exact hd.neg
  have hpoint (x : V₃) : (∫ t in (0 : ℝ)..T, F x t) = ‖u₀ x‖ ^ 2 - ‖v x T‖ ^ 2 := by
    let e := fun t : ℝ => -(‖v x t‖ ^ 2)
    have hv1 : ContDiffOn ℝ 1 (v x ·) (Ici 0) := (htime x).of_le (by decide)
    have h1 : ContDiffOn ℝ 1 e (Ici 0) := by
      first
      | exact hv1.norm_sq.neg
      | simpa only [e, real_inner_self_eq_norm_sq] using (hv1.inner ℝ hv1).neg
      | dsimp [e]; fun_prop
    have hc : ContinuousOn (derivWithin e (Ici 0)) (Ici 0) := by
      first
      | exact h1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
      | exact h1.continuousOn_derivWithin le_rfl (uniqueDiffOn_Ici 0)
      | exact (h1.continuousOn_fderivWithin (uniqueDiffOn_Ici 0) le_rfl).clm_apply
          continuousOn_const
    have hcF : ContinuousOn (F x) (Ici 0) := by
      apply hc.congr
      intro t ht
      have hd := (hbal x t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
      first | exact hd.symm | exact hd
    have hsub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ ht => ht.1
    have hint : IntervalIntegrable (F x) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact hcF.mono hsub
    have H : (∫ t in (0 : ℝ)..T, F x t) = e T - e 0 := by
      first
      | apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
          (h1.continuousOn.mono hsub) _ hint
        intro t ht
        exact (hbal x t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      | apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
          (h1.continuousOn.mono hsub) _ hint
        intro t ht
        have ht0 : 0 ≤ t := by first | exact ht.1 | exact ht.1.le
        apply (hbal x t ht0).mono
        intro y hy
        exact ht0.trans (by first | exact hy | exact le_of_lt hy)
    calc
      _ = e T - e 0 := H
      _ = _ := by dsimp [e]; rw [h.init]; ring
  have hL2 (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => ‖v x t‖ ^ 2) := by
    have hm : MemLp (fun x => ‖v x t‖) 2 := h.square_integrable t ht
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  have hi : Integrable (fun x => ‖u₀ x‖ ^ 2) := by
    simpa only [h.init] using hL2 0 le_rfl
  change Integrable (fun x : V₃ => ∫ t in (0 : ℝ)..T, F x t) ∧
    (∫ x : V₃, ∫ t in (0 : ℝ)..T, F x t) = _
  rw [funext hpoint]
  exact ⟨hi.sub (hL2 T hT), integral_sub hi (hL2 T hT)⟩
```
