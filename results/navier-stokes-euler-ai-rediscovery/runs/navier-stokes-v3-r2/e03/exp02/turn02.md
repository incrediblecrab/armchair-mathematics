```lean
private theorem core_halfSq_fderiv (u : V) :
    HasFDerivAt (fun z : V => ‖z‖ ^ 2 / 2) (innerSL ℝ u) u := by
  have h : HasFDerivAt (fun z : V => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    first | exact hasFDerivAt_norm_sq u | exact?
  convert h.div_const 2 using 1 <;> ext z <;> simp [smul_smul] <;> ring

private theorem core_div_smul {q : V → ℝ} {w : V → V} (x : V)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x) :
    divR (fun y => q y • w y) x =
      q x * divR w x + fderiv ℝ q x (w x) := by
  unfold divR
  rw [(hq.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  let L := (fderiv ℝ w x : V →ₗ[ℝ] V)
  let Q := (fderiv ℝ q x : V →ₗ[ℝ] ℝ)
  first
  | change LinearMap.trace ℝ V (q x • L + Q.smulRight (w x)) = _
  | change LinearMap.trace ℝ V (Q.smulRight (w x) + q x • L) = _
  simp [map_add, map_smul, LinearMap.trace_smulRight, L, Q, add_comm]

private theorem core_transport_div {w : V → V} {p : V → ℝ} (x : V)
    (hw : DifferentiableAt ℝ w x) (hp : DifferentiableAt ℝ p x)
    (hz : divR w x = 0) :
    divR (fun y => (‖w y‖ ^ 2 / 2 + p y) • w y) x =
      inner ℝ (w x) (fderiv ℝ w x (w x) + gradient p x) := by
  have he := (core_halfSq_fderiv (w x)).comp x hw.hasFDerivAt
  have hq := he.add hp.hasFDerivAt
  rw [core_div_smul x hq.differentiableAt hw, hz, mul_zero, zero_add, hq.fderiv,
    inner_add_right]
  change inner ℝ (w x) (fderiv ℝ w x (w x)) + fderiv ℝ p x (w x) =
    inner ℝ (w x) (fderiv ℝ w x (w x)) + inner ℝ (w x) (gradient p x)
  rw [real_inner_comm (w x) (gradient p x)]
  congr 1
  first | solve | simp [gradient] | exact?

set_option pp.notation false in
#check fun (w : V → V) (x : V) => Δ w x

example (w : V → V) (x : V) (b : OrthonormalBasis (Fin 3) ℝ V) :
    Δ w x = ∑ i, iteratedFDeriv ℝ 2 w x ![b i, b i] := by
  first | exact? | apply congrFun _ x; exact?
```
