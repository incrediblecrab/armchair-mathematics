```lean
open Set InnerProductSpace
open scoped InnerProductSpace Laplacian

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- The pointwise kinetic-energy balance in flux form, without assuming
global existence, spatial integrability, or an energy inequality. -/
theorem local_kinetic_energy_flux_balance
    {nu : ℝ} {v f : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ} {x : V₃} {t : ℝ}
    (ht : DifferentiableWithinAt ℝ (v x) (Ici 0) t)
    (hv : DifferentiableAt ℝ (v · t) x)
    (hp : DifferentiableAt ℝ (p · t) x)
    (hd : divR (v · t) x = 0)
    (he : derivWithin (v x) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t) :
    HasDerivWithinAt (fun s => ‖v x s‖ ^ 2 / 2)
      (⟪v x t, nu • Δ (v · t) x + f x t⟫_ℝ -
        divR (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x)
      (Ici 0) t := by
  let L := fderiv ℝ (v · t) x
  let D := (innerSL ℝ (v x t)).comp L + fderiv ℝ (p · t) x
  let H := ‖v x t‖ ^ 2 / 2 + p x t
  have hn : HasFDerivAt (fun w : V₃ => ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (v x t)) (v x t) := by
    first
    | simpa [two_smul] using (hasStrictFDerivAt_norm_sq (v x t)).hasFDerivAt
    | exact?
  have hq : HasFDerivAt (fun w : V₃ => ‖w‖ ^ 2 / 2)
      (innerSL ℝ (v x t)) (v x t) := by
    convert hn.const_smul ((2 : ℝ)⁻¹) using 1
    · ext w
      change ‖w‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖w‖ ^ 2
      ring
    · norm_num [smul_smul]
  have hhead : HasFDerivAt (fun y => ‖v y t‖ ^ 2 / 2 + p y t) D x :=
    (hq.comp x hv.hasFDerivAt).add hp.hasFDerivAt
  have hflux : divR (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x =
      D (v x t) := by
    have hz : LinearMap.trace ℝ V₃ L.toLinearMap = 0 := hd
    have hr : LinearMap.trace ℝ V₃ (D.toLinearMap.smulRight (v x t)) =
        D (v x t) := by
      first
      | exact LinearMap.trace_smulRight _ _
      | solve | simp
      | exact?
    unfold divR
    rw [(hhead.smul hv.hasFDerivAt).fderiv]
    first
    | change LinearMap.trace ℝ V₃
        (H • L.toLinearMap + D.toLinearMap.smulRight (v x t)) = _
    | change LinearMap.trace ℝ V₃
        (D.toLinearMap.smulRight (v x t) + H • L.toLinearMap) = _
    simp only [map_add, map_smul, hz, hr, smul_zero, zero_add, add_zero]
  have hg : ⟪gradient (p · t) x, v x t⟫_ℝ = fderiv ℝ (p · t) x (v x t) := by
    first
    | solve | simp [gradient]
    | exact?
  have hm := congrArg (fun z : V₃ => ⟪v x t, z⟫_ℝ) he
  dsimp only at hm
  simp only [inner_add_right, inner_sub_right] at hm
  have hscalar : innerSL ℝ (v x t) (derivWithin (v x) (Ici 0) t) =
      ⟪v x t, nu • Δ (v · t) x + f x t⟫_ℝ -
        divR (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x := by
    rw [hflux]
    change ⟪v x t, derivWithin (v x) (Ici 0) t⟫_ℝ =
      ⟪v x t, nu • Δ (v · t) x + f x t⟫_ℝ -
        (⟪v x t, fderiv ℝ (v · t) x (v x t)⟫_ℝ + fderiv ℝ (p · t) x (v x t))
    rw [inner_add_right, ← hg, real_inner_comm (gradient (p · t) x) (v x t)]
    linarith only [hm]
  rw [← hscalar]
  exact hq.comp_hasDerivWithinAt t ht.hasDerivWithinAt
```
