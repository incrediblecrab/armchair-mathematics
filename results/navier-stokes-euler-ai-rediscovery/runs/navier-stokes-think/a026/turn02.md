```lean
open ContDiff Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2000000 in
theorem NSGlobalSol.relative_energy_flux_at
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (hs : NSGlobalSol ν u₀ f v p)
    (w : V₃ → ℝ → V₃) (q : V₃ → ℝ → ℝ)
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0))
    (hq : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ici 0))
    (x : V₃) (t : ℝ) (ht : 0 ≤ t) (hwdiv : divR (w · t) x = 0) :
    let d := fun (y : V₃) (s : ℝ) => v y s - w y s
    let k := fun (y : V₃) (s : ℝ) => ⟪d y s, d y s⟫_ℝ
    let R := derivWithin (w x) (Ici 0) t + fderiv ℝ (w · t) x (w x t) -
      (ν • Δ (w · t) x - gradient (q · t) x + f x t)
    derivWithin (k x) (Ici 0) t +
        divR (fun y => k y t • v y t) x +
        2 * divR (fun y => (p y t - q y t) • d y t) x =
      2 * ⟪ν • (Δ (v · t) x - Δ (w · t) x) - R -
        fderiv ℝ (w · t) x (d x t), d x t⟫_ℝ := by
  intro d k R
  have space_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : V₃ → ℝ → F) (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici 0)) :
      DifferentiableAt ℝ (g · t) x := by
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
      fun y _ => ⟨mem_univ y, ht⟩
    have hi : DifferentiableOn ℝ (fun y : V₃ => (y, t)) univ := by fun_prop
    exact (differentiableOn_univ.mp ((hg.differentiableOn (by norm_num)).comp hi hm)) x
  have time_slice (g : V₃ → ℝ → V₃)
      (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici 0)) :
      DifferentiableWithinAt ℝ (g x) (Ici 0) t := by
    have hm : MapsTo (fun s : ℝ => (x, s)) (Ici 0) (univ ×ˢ Ici 0) :=
      fun _ hs' => ⟨mem_univ x, hs'⟩
    have hi : DifferentiableOn ℝ (fun s : ℝ => (x, s)) (Ici 0) := by fun_prop
    exact ((hg.differentiableOn (by norm_num)).comp hi hm) t ht
  have hvx := space_slice v hs.velocity_smooth
  have hwx := space_slice w hw
  have hpx := space_slice p hs.pressure_smooth
  have hqx := space_slice q hq
  let T := derivWithin (v x) (Ici 0) t - derivWithin (w x) (Ici 0) t
  let B := fderiv ℝ (v · t) x - fderiv ℝ (w · t) x
  have hT : HasDerivWithinAt (d x) T (Ici 0) t :=
    (time_slice v hs.velocity_smooth).hasDerivWithinAt.sub
      (time_slice w hw).hasDerivWithinAt
  have hB : HasFDerivAt (d · t) B x := hvx.hasFDerivAt.sub hwx.hasFDerivAt
  have hud : UniqueDiffWithinAt ℝ (Ici 0) t := by
    first | exact uniqueDiffOn_Ici 0 t ht | exact uniqueDiffOn_Ici t ht | exact?
  have hkt : derivWithin (k x) (Ici 0) t = 2 * ⟪T, d x t⟫_ℝ := by
    change derivWithin (fun s => ⟪d x s, d x s⟫_ℝ) _ _ = _
    first
    | rw [(hT.inner ℝ hT).derivWithin hud]
    | rw [(hT.inner hT).derivWithin hud]
    rw [real_inner_comm (d x t) T]
    ring
  have hkx : DifferentiableAt ℝ (k · t) x := by
    first
    | exact hB.differentiableAt.inner ℝ hB.differentiableAt
    | exact hB.differentiableAt.inner hB.differentiableAt
  have hk_apply : fderiv ℝ (k · t) x (v x t) = 2 * ⟪B (v x t), d x t⟫_ℝ := by
    change fderiv ℝ (fun y => ⟪d y t, d y t⟫_ℝ) x (v x t) = _
    first | rw [(hB.inner ℝ hB).fderiv] | rw [(hB.inner hB).fderiv]
    first
    | change ⟪d x t, B (v x t)⟫_ℝ + ⟪B (v x t), d x t⟫_ℝ = _
    | change ⟪B (v x t), d x t⟫_ℝ + ⟪d x t, B (v x t)⟫_ℝ = _
    rw [real_inner_comm (d x t) (B (v x t))]
    ring
  have product_div (a : V₃ → ℝ) (b : V₃ → V₃)
      (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
      divR (fun y => a y • b y) x =
        fderiv ℝ a x (b x) + a x * divR b x := by
    have htr : LinearMap.trace ℝ V₃
        ((fderiv ℝ a x).toLinearMap.smulRight (b x)) = fderiv ℝ a x (b x) := by
      first | apply LinearMap.trace_smulRight | solve_by_elim | exact?
    change LinearMap.trace ℝ V₃ (fderiv ℝ (a • b) x).toLinearMap =
      fderiv ℝ a x (b x) + a x * LinearMap.trace ℝ V₃ (fderiv ℝ b x).toLinearMap
    rw [fderiv_smul ha hb]
    first
    | change LinearMap.trace ℝ V₃
        (a x • (fderiv ℝ b x).toLinearMap + (fderiv ℝ a x).toLinearMap.smulRight (b x)) = _
    | change LinearMap.trace ℝ V₃
        ((fderiv ℝ a x).toLinearMap.smulRight (b x) + a x • (fderiv ℝ b x).toLinearMap) = _
    simp only [map_add, map_smul, htr, smul_eq_mul] <;> ring
  have hdivd : divR (d · t) x = 0 := by
    unfold divR
    rw [hB.fderiv]
    change LinearMap.trace ℝ V₃
      ((fderiv ℝ (v · t) x).toLinearMap - (fderiv ℝ (w · t) x).toLinearMap) = 0
    rw [map_sub]
    change divR (v · t) x - divR (w · t) x = 0
    rw [hs.div_free x t ht, hwdiv, sub_zero]
  have hflux : divR (fun y => k y t • v y t) x = 2 * ⟪B (v x t), d x t⟫_ℝ := by
    rw [product_div (k · t) (v · t) hkx hvx, hs.div_free x t ht, mul_zero, add_zero, hk_apply]
  have grad_apply (a : V₃ → ℝ) (ha : DifferentiableAt ℝ a x) (z : V₃) :
      fderiv ℝ a x z = ⟪gradient a x, z⟫_ℝ := by
    first
    | exact congrArg (fun L : V₃ →L[ℝ] ℝ => L z) ha.hasGradientAt.hasFDerivAt.fderiv
    | exact?
  have hpflux : divR (fun y => (p y t - q y t) • d y t) x =
      ⟪gradient (p · t) x - gradient (q · t) x, d x t⟫_ℝ := by
    have hDP : HasFDerivAt (fun y => p y t - q y t)
        (fderiv ℝ (p · t) x - fderiv ℝ (q · t) x) x :=
      hpx.hasFDerivAt.sub hqx.hasFDerivAt
    rw [product_div (fun y => p y t - q y t) (d · t) (hpx.sub hqx) hB.differentiableAt,
      hdivd, mul_zero, add_zero, hDP.fderiv]
    change fderiv ℝ (p · t) x (d x t) - fderiv ℝ (q · t) x (d x t) = _
    rw [grad_apply _ hpx, grad_apply _ hqx]
    first | rw [inner_sub_left] | rw [sub_inner]
  have hvec : T + B (v x t) + (gradient (p · t) x - gradient (q · t) x) =
      ν • (Δ (v · t) x - Δ (w · t) x) - R - fderiv ℝ (w · t) x (d x t) := by
    simp only [T, B, R, d, ContinuousLinearMap.sub_apply, map_sub, smul_sub]
    rw [eq_sub_of_add_eq (hs.equation x t ht)]
    abel
  rw [hkt, hflux, hpflux, ← hvec]
  simp only [inner_add_left]
  ring
```
