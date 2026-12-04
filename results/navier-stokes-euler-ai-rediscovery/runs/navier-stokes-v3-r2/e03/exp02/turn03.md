```lean
private theorem core_halfSq_fderiv (u : V) :
    HasFDerivAt (fun z : V => ‖z‖ ^ 2 / 2) (innerSL ℝ u) u := by
  have h : HasFDerivAt (fun z : V => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    first
    | exact (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    | simpa using (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq
    | have hi := ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt (x := u)).clm_apply
          (hasFDerivAt_id (𝕜 := ℝ) u)
      convert hi using 1
      · ext z; simp [real_inner_self_eq_norm_sq]
      · ext z; simp [two_smul, real_inner_comm z u]
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hh := B.hasFDerivAt.comp u h
  convert hh using 1
  · ext z; simp [Function.comp_def, B, div_eq_inv_mul]
  · ext z; simp [B] <;> ring

private theorem core_div_smul {q : V → ℝ} {w : V → V} (x : V)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x) :
    divR (fun y => q y • w y) x =
      q x * divR w x + fderiv ℝ q x (w x) := by
  change LinearMap.trace ℝ V (fderiv ℝ (q • w) x : V →ₗ[ℝ] V) = _
  rw [(hq.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  let L := (fderiv ℝ w x : V →ₗ[ℝ] V)
  let Q := (fderiv ℝ q x : V →ₗ[ℝ] ℝ)
  first
  | change LinearMap.trace ℝ V (q x • L + Q.smulRight (w x)) = _
  | change LinearMap.trace ℝ V (Q.smulRight (w x) + q x • L) = _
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
  rw [real_inner_comm (w x) (gradient p x)]
  congr 1
  exact (congrArg (fun l : V →L[ℝ] ℝ => l (w x))
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply (fderiv ℝ p x))).symm

example (w : V → V) (x : V) (b : OrthonormalBasis (Fin 3) ℝ V) :
    Δ w x = ∑ i, iteratedFDeriv ℝ 2 w x ![b i, b i] := by
  unfold Laplacian.laplacian
  trace_state
  sorry

#check Laplacian.laplacian_eq_sum
#check Laplacian.laplacian_eq_sum_of_orthonormalBasis
#check iteratedFDeriv_two_apply
#check integral_fderiv_apply_eq_zero_of_integrable
#check HasFDerivAt.clm_apply
#check HasFDerivAt.norm_sq
#check HasFDerivAt.inner
```
