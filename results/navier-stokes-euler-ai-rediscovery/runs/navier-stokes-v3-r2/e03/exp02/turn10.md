REPORT:

Neither `answer_P` nor `answer_notP` is established. The verified result is a necessary condition on a shrinking core: **on arbitrarily late stages, the signed cutoff terms must account for a loss of at least \((1/2-\varepsilon)\) of the tracked energy**, for every \(\varepsilon>0\). This is a loss from the moving observation region; it need not be energy physically transported outward by the fluid.

**Stage estimate.** Write \(E_j=r_jR_j^2\), let \(r_{j+1}=r_j/2>0\), and suppose
\[
E_{j+1}-E_j=F_j-D_j,\qquad D_j\le A r_jR_j,\qquad
0\le R_j\le C(j+1),\qquad R_j\longrightarrow\infty .
\]
Here \(D_j\) is dissipation and \(F_j\) is the signed sum of the cutoff terms. Set \(L=C+1\). After every index \(N\) there is a \(j\ge N\) with \(R_{j+1}\le R_j+L\): otherwise induction gives \(R_{N+k}\ge R_N+Lk\), and the linear upper bound would imply \(k\le C(N+1)-R_N\) for every natural \(k\). Choose such a stage late enough that \(R_j\ge L\) and \(\varepsilon R_j\ge A+3L/2\). Then
\[
R_{j+1}^2\le (R_j+L)^2\le R_j^2+3LR_j,
\]
so the exact balance gives
\[
-F_j=E_j-E_{j+1}-D_j
\ge r_j\left(\tfrac12 R_j^2-(A+3L/2)R_j\right)
\ge (\tfrac12-\varepsilon)E_j .
\]
Thus an eventual one-sided upper bound \(-F_j=o(E_j)\) would already exclude this regime; an absolute-value estimate is unnecessary.

The coefficient \(1/2\) cannot be improved from these hypotheses alone. Take \(r_j=2^{-j}\), \(R_j=j+1\), \(D_j=r_jR_j\), and define \(F_j=E_{j+1}-E_j+D_j\). Then exactly
\[
\frac{-F_j}{E_j}
=1-\tfrac12(1+1/R_j)^2-1/R_j
=\tfrac12-2/R_j-1/(2R_j^2).
\]
This is a scalar example, not a Navier–Stokes evolution.

**Connection to the PDE.** Turn 4 compiled the pointwise transport identity for `NSGlobalSol`, including at \(t=0\) with `derivWithin`. With \(e=|v|^2/2\), it is
\[
\partial_t e+\operatorname{div}((e+p)v)=v\cdot(\nu\Delta v+f).
\]
For \(\nu=1\), \(f=0\), the spatial Hessian product rule gives \(v\cdot\Delta v=\Delta e-|\nabla v|^2\). For a smooth moving cutoff \(\chi\) supported in a common compact spatial set on the stage \([a,b]\), the product rule and differentiation under the integral give \(\frac d{dt}\int\chi e=\int(e\partial_t\chi+\chi\partial_t e)\). Integrating the Laplacian by parts twice and the divergence once, then integrating in time, yields the stage balance with
\[
F_j=\int_a^b\!\!\int \big[e(\partial_t\chi+\Delta\chi)+(e+p)v\cdot\nabla\chi\big],
\qquad
D_j=\int_a^b\!\!\int\chi|\nabla v|^2 .
\]
No pressure decay at infinity is needed: all spatial tests are compactly supported. In particular \(\int v\cdot\nabla\chi=-\int\chi\,\operatorname{div}v=0\), so any spatial constant \(c(t)\) can be subtracted from \(p\).

**What remains uncontrolled.** For \(\chi=\phi(y)\), \(y=(x-X(t))/\rho(t)\), the motion and kinetic transport terms combine *before* estimating:
\[
e(\partial_t\chi+v\cdot\nabla\chi)
=\rho^{-1}e\,(v-\dot X-\dot\rho\,y)\cdot\nabla\phi(y).
\]
On a turnover stage of duration \(r^2/R\) with \(\rho\asymp r\), the annular space-time volume is \(O(r^5/R)\). Even granting speeds \(O(R/r)\) for both fluid and boundary, and pressure oscillation \(O((R/r)^2)\), the direct bound for relative kinetic transport and pressure transport is \(O((r^5/R)(R/r)^3/r)=O(rR^2)\). Only the cutoff Laplacian gains a factor of \(R\): its bound is \(O((r^5/R)(R/r)^2/r^2)=O(rR)\). Thus the transport estimate is exactly large enough to permit the verified loss. The cutoff identity identifies what to estimate, but does not supply the needed cancellation or smallness. Nor was it shown that an arbitrary hypothetical breakdown admits these stages.

**Lean status.** The stage result below compiled in turn 1. The pointwise identity and its dependencies below compiled in turn 4. In turn 9 the Hessian identity `core_halfSq_lap`, the spatial tests `core_test_lap` and `core_test_div`, and the pressure cancellation `core_pressure_constant` elaborated before the error. The combined spatial slice proof did **not** compile: `rw [integral_sub (ha.sub hb) hd]` did not match the pointwise subtraction under the integral. The moving-time integral identity above is an analytic deduction, not a claimed Lean theorem.

```lean
private theorem core_frequent_small_increment (R : ℕ → ℝ) (C : ℝ)
    (hlin : ∀ j : ℕ, R j ≤ C * ((j : ℝ) + 1)) (N : ℕ) :
    ∃ j ≥ N, R (j + 1) ≤ R j + (C + 1) := by
  by_contra! h
  have grow (k : ℕ) : R N + (C + 1) * (k : ℝ) ≤ R (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := h (N + k) (by omega)
      simp only [Nat.cast_succ, Nat.add_succ]
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (C * ((N : ℝ) + 1) - R N)
  have hl := grow k
  have hu := hlin (N + k)
  rw [Nat.cast_add] at hu
  nlinarith

private theorem core_frequent_cutoff_loss
    (r R D F : ℕ → ℝ) (A C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ j, 0 < r j) (hR : ∀ j, 0 ≤ R j)
    (hhalf : ∀ j, r (j + 1) = r j / 2)
    (hlin : ∀ j : ℕ, R j ≤ C * ((j : ℝ) + 1))
    (hlarge : ∀ B : ℝ, ∃ M : ℕ, ∀ j ≥ M, B ≤ R j)
    (hD : ∀ j, D j ≤ A * r j * R j)
    (hbalance : ∀ j, r (j + 1) * R (j + 1) ^ 2 - r j * R j ^ 2 = F j - D j)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ j ≥ N, (1 / 2 - ε) * (r j * R j ^ 2) ≤ -F j := by
  let L : ℝ := C + 1
  have hL₀ : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨M, hM⟩ := hlarge (max L ((A + 3 * L / 2) / ε))
  obtain ⟨j, hj, hj'⟩ := core_frequent_small_increment R C hlin (max N M)
  have hstep : R (j + 1) ≤ R j + L := hj'
  have hbig := hM j ((le_max_right N M).trans hj)
  have hL : L ≤ R j := (le_max_left _ _).trans hbig
  have he := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hbig)
  have hsq : R (j + 1) ^ 2 ≤ R j ^ 2 + 3 * L * R j := by
    have hprod := mul_nonneg (sub_nonneg.mpr hstep)
      (add_nonneg (add_nonneg (hR j) hL₀) (hR (j + 1)))
    nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hscalar : (1 / 2 - ε) * R j ^ 2 ≤
      R j ^ 2 - R (j + 1) ^ 2 / 2 - A * R j := by
    nlinarith [mul_le_mul_of_nonneg_right he (hR j)]
  have hscaled := mul_le_mul_of_nonneg_left hscalar (hr j).le
  have hb := hbalance j
  rw [hhalf j] at hb
  refine ⟨j, (le_max_left N M).trans hj, ?_⟩
  nlinarith [hD j]
```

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
```
