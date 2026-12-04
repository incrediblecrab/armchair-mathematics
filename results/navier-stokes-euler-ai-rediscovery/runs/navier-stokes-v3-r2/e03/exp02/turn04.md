```lean
private theorem core_halfSq_fderiv (u : V) :
    HasFDerivAt (fun z : V => ‖z‖ ^ 2 / 2) (innerSL ℝ u) u := by
  have h : HasFDerivAt (fun z : V => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    convert (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq using 1 <;>
      first | rfl | (ext z; simp [two_smul, two_mul] <;> rfl)
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hh := B.hasFDerivAt.comp u h
  convert hh using 1
  · ext z; simp [B, div_eq_inv_mul]
  · ext z; simp [B] <;> ring

private theorem core_div_smul {q : V → ℝ} {w : V → V} (x : V)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x) :
    divR (fun y => q y • w y) x =
      q x * divR w x + fderiv ℝ q x (w x) := by
  change LinearMap.trace ℝ V (fderiv ℝ (q • w) x : V →ₗ[ℝ] V) = _
  rw [(hq.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  let L := (fderiv ℝ w x : V →ₗ[ℝ] V)
  let Q := (fderiv ℝ q x : V →ₗ[ℝ] ℝ)
  change LinearMap.trace ℝ V (q x • L + Q.smulRight (w x)) = _
  simp [map_add, map_smul, LinearMap.trace_smulRight, L, Q, divR, add_comm]

private theorem core_transport_div {w : V → V} {p : V → ℝ} (x : V)
    (hw : DifferentiableAt ℝ w x) (hp : DifferentiableAt ℝ p x)
    (hz : divR w x = 0) :
    divR (fun y => (‖w y‖ ^ 2 / 2 + p y) • w y) x =
      inner ℝ (w x) (fderiv ℝ w x (w x) + gradient p x) := by
  let q : V → ℝ := fun y => ‖w y‖ ^ 2 / 2 + p y
  have hq : HasFDerivAt q ((innerSL ℝ (w x)).comp (fderiv ℝ w x) + fderiv ℝ p x) x :=
    ((core_halfSq_fderiv (w x)).comp x hw.hasFDerivAt).add hp.hasFDerivAt
  change divR (fun y => q y • w y) x = _
  rw [core_div_smul x hq.differentiableAt hw, hz, mul_zero, zero_add, hq.fderiv,
    inner_add_right]
  change inner ℝ (w x) (fderiv ℝ w x (w x)) + fderiv ℝ p x (w x) =
    inner ℝ (w x) (fderiv ℝ w x (w x)) + inner ℝ (w x) (gradient p x)
  apply congrArg (_ + ·)
  calc
    fderiv ℝ p x (w x) = inner ℝ (gradient p x) (w x) :=
      (congrArg (fun l : V →L[ℝ] ℝ => l (w x))
        ((InnerProductSpace.toDual ℝ V).apply_symm_apply (fderiv ℝ p x))).symm
    _ = _ := real_inner_comm _ _

private theorem core_energy_transport {ν : ℝ} {u₀ : V → V} {f v : V → ℝ → V}
    {p : V → ℝ → ℝ} (h : NSGlobalSol ν u₀ f v p) (x : V) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t +
      divR (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x =
      inner ℝ (v x t) (ν • Δ (v · t) x + f x t) := by
  have hs : ∀ (y : V) (_ : y ∈ (univ : Set V)), (y, t) ∈ (univ : Set V) ×ˢ Ici 0 :=
    fun y _ => ⟨mem_univ y, ht⟩
  have hvs : ContDiffOn ℝ ∞ (v · t) univ :=
    h.velocity_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs
  have hps : ContDiffOn ℝ ∞ (p · t) univ :=
    h.pressure_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs
  have hvt : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun s hst => ⟨mem_univ x, hst⟩)
  have he := (core_halfSq_fderiv (v x t)).comp_hasDerivWithinAt t
    ((hvt.differentiableOn (by simp) t ht).hasDerivWithinAt)
  have htime : derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t =
      inner ℝ (v x t) (derivWithin (v x ·) (Ici 0) t) := by
    apply he.derivWithin
    first | exact uniqueDiffOn_Ici 0 t ht | exact uniqueDiffOn_Ici t ht | exact?
  rw [htime, core_transport_div x ((contDiffOn_univ.mp hvs).differentiable (by simp) x)
    ((contDiffOn_univ.mp hps).differentiable (by simp) x) (h.div_free x t ht)]
  have heq := congrArg (inner ℝ (v x t)) (h.equation x t ht)
  simp only [inner_add_right, inner_sub_right] at heq ⊢
  linarith

example (w : V → V) (x : V) : Δ w x = Δ w x := by
  conv_lhs =>
    unfold Laplacian.laplacian
    unfold instLaplacian
  trace_state
  rfl
```
