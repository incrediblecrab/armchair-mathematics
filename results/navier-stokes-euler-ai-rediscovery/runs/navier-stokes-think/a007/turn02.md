```lean
section

open ContDiff Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
theorem NSGlobalSol.hasDerivWithinAt_cutoff_energy
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {φ : V₃ → ℝ} {x : V₃}
    (hφ : DifferentiableAt ℝ φ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => φ x * (‖v x s‖ ^ 2 / 2))
      (φ x * (ν * ⟪v x t, Δ (v · t) x⟫_ℝ + ⟪v x t, f x t⟫_ℝ) +
        (‖v x t‖ ^ 2 / 2 + p x t) * fderiv ℝ φ x (v x t) -
        divR (fun y => (φ y * (‖v y t‖ ^ 2 / 2 + p y t)) • v y t) x)
      (Ici 0) t := by
  classical
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a : V₃ → ℝ → F} (ha : ContDiffOn ℝ ∞ (↿a) (univ ×ˢ Ici 0)) :
      DifferentiableAt ℝ (a · t) x := by
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
      fun y _ => ⟨mem_univ y, ht⟩
    exact (contDiffOn_univ.mp (ha.comp (by fun_prop) hm)).differentiable (by simp) x
  have dv := slice h.velocity_smooth
  have dp := slice h.pressure_smooth
  have hm : MapsTo (fun s : ℝ => (x, s)) (Ici 0) (univ ×ˢ Ici 0) :=
    fun _ hs => ⟨mem_univ x, hs⟩
  have dt : DifferentiableWithinAt ℝ (v x) (Ici 0) t :=
    (h.velocity_smooth.comp (by fun_prop) hm).differentiableOn (by simp) t ht
  let Q : V₃ → ℝ := fun z => ‖z‖ ^ 2 / 2
  have hQ (z : V₃) : HasFDerivAt Q (innerSL ℝ z) z := by
    have hs : HasFDerivAt (fun y : V₃ => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      first
      | exact hasFDerivAt_norm_sq z
      | simpa [two_smul] using (hasFDerivAt_norm_sq z)
      | simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
      | exact?
    convert hs.const_smul ((2 : ℝ)⁻¹) using 1
    · funext y
      change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
      ring
    · norm_num [smul_smul]
  let w := v x t
  let H : V₃ → ℝ := fun y => Q (v y t) + p y t
  let g : V₃ → ℝ := fun y => φ y * H y
  have dH := ((hQ w).comp x dv.hasFDerivAt).add dp.hasFDerivAt
  have dg := hφ.hasFDerivAt.mul dH
  have hgw : fderiv ℝ g x w =
      φ x * (⟪w, fderiv ℝ (v · t) x w⟫_ℝ + fderiv ℝ (p · t) x w) +
        H x * fderiv ℝ φ x w := by
    rw [show fderiv ℝ g x = _ from dg.fderiv] <;>
      simp [H, Function.comp_apply, smul_eq_mul, add_comm] <;> ring
  have hdiv : divR (fun y => g y • v y t) x = fderiv ℝ g x w := by
    have hz : LinearMap.trace ℝ V₃ (fderiv ℝ (v · t) x).toLinearMap = 0 :=
      h.div_free x t ht
    have hr : LinearMap.trace ℝ V₃ ((fderiv ℝ g x).toLinearMap.smulRight w) =
        fderiv ℝ g x w := by
      first
      | solve | simp
      | exact?
      | let b := Module.Free.chooseBasis ℝ V₃
        letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℝ V₃)
        rw [LinearMap.trace_eq_matrix_trace ℝ b]
        conv_rhs => rw [← b.sum_repr w, map_sum]
        simp [Matrix.trace, LinearMap.toMatrix_apply, mul_comm]
    have hg : DifferentiableAt ℝ g x := dg.differentiableAt
    change LinearMap.trace ℝ V₃
      (fderiv ℝ (g • (fun y : V₃ => v y t)) x).toLinearMap = fderiv ℝ g x w
    rw [(hg.hasFDerivAt.smul dv.hasFDerivAt).fderiv]
    first
    | change LinearMap.trace ℝ V₃
        (g x • (fderiv ℝ (v · t) x).toLinearMap +
          (fderiv ℝ g x).toLinearMap.smulRight w) = _
    | change LinearMap.trace ℝ V₃
        ((fderiv ℝ g x).toLinearMap.smulRight w +
          g x • (fderiv ℝ (v · t) x).toLinearMap) = _
    simp only [map_add, map_smul, hz, hr, smul_zero, add_zero, zero_add]
  have hpwork : fderiv ℝ (p · t) x w = ⟪w, gradient (p · t) x⟫_ℝ := by
    rw [← real_inner_comm w]
    symm
    first
    | change ((InnerProductSpace.toDual ℝ V₃) (gradient (p · t) x)) w = _
      simpa [gradient]
    | exact?
  have he :
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ + ⟪w, fderiv ℝ (v · t) x w⟫_ℝ =
        ν * ⟪w, Δ (v · t) x⟫_ℝ - ⟪w, gradient (p · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ := by
    simpa only [inner_add_right, inner_sub_right, real_inner_smul_right] using
      congrArg (fun z : V₃ => ⟪w, z⟫_ℝ) (h.equation x t ht)
  have hk : HasDerivWithinAt (fun s => Q (v x s))
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ (Ici 0) t :=
    (hQ w).comp_hasDerivWithinAt t dt.hasDerivWithinAt
  change HasDerivWithinAt (fun s => φ x * Q (v x s))
    (φ x * (ν * ⟪w, Δ (v · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ) +
      H x * fderiv ℝ φ x w - divR (fun y => g y • v y t) x) (Ici 0) t
  rw [hdiv, hgw, hpwork]
  convert hk.const_mul (φ x) using 1
  linear_combination -(φ x) * he

end
```
