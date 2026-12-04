REPORT:

Neither `answer_P` nor `answer_notP` is proved. The proposed exclusion does work: **a smooth axisymmetric, swirl-free ancient Euler solution on \(\mathbb R^3\) with uniformly bounded energy and \(\|\omega(s)\|_\infty\le M/|s|\) is zero.** The Lean result proves the quantitative step: a set of material labels on which the transported \(|\omega^\theta/r|\) stays above a positive threshold has zero volume. The deduction from the Euler equations to the hypotheses on those labels is analytic, not Lean-verified.

**Why the limit is swirl-free.** Write \(\Gamma(x,u)=x_1u_2-x_2u_1\). Admissibility with \(m=0,K=1\) gives \(\sup_x|\Gamma(x,u_0(x))|<\infty\), since \(|\Gamma|\le |x||u_0(x)|\). On a classical axisymmetric branch, \(D_t\Gamma=-\partial_\theta p=0\): the pressure gradient is rotation-equivariant by the equation, and rotating the pressure cannot change its additive constant since the rotation fixes the axis. Thus the initial bound \(B\) holds along material paths. For a center \(c\) on the axis and \(x=c+\lambda^{2/5}y\), the exact identity is
\[
\Gamma(y,\lambda^{3/5}u(x,t))=\lambda^{1/5}\Gamma(x,u(x,t)).
\]
Consequently even *pointwise* convergence of the rescaled velocities suffices to give zero swirl in the limit. The energy scaling has factor \(\lambda^{6/5}\lambda^{-6/5}=1\), and the curl scales as \(\omega_\lambda=\lambda\omega\). Thus a smooth limit inherits the energy bound by Fatou and inherits the stated Type-I bound if the original branch has it.

**Why the ancient limit is zero.** Fix an arbitrary observation time \(-\sigma<0\). Off the axis, let \(q=\omega^\theta/r\). In swirl-free axisymmetry, \(\omega=\omega^\theta e_\theta\); the stretching equation gives \(D_t\omega^\theta=(u^r/r)\omega^\theta\). Since \(D_t r=u^r\), it follows that \(D_t q=0\).

The backward flow exists on every finite slab \([-R,-\sigma]\); smoothness alone on an unbounded spatial domain need not guarantee this, but the stated bounds suffice. Indeed, let \(G\) be the Newton kernel times a smooth compact cutoff equal to one near zero. Then \(-\Delta G=\delta_0+g\) for smooth compactly supported \(g\), and \(\nabla G\in L^1\). From \(-\Delta u=\nabla\times\omega\),
\[
u+g*u=\nabla\times(G*\omega).
\]
Hence \(\|u\|_\infty\le C\|\nabla G\|_1\|\omega\|_\infty+\|g\|_2\|u\|_2\), uniformly on the slab. Trajectories cannot escape in finite time, and their Jacobian is one by incompressibility. Rotation symmetry and uniqueness keep off-axis trajectories off the axis.

For \(d,\delta>0\), take \(A=\{a\in B_d:r(a)>0,\ |q(a,-\sigma)|\ge\delta\}\). Let \(F_R(a)\) be the ancestor at \(-R\), and \(Z_R(a)\) its axial coordinate. There are two estimates:

1. Transport and the Type-I bound give \(r(F_R(a))\delta\le M/R\). Thus the ancestors with \(|Z_R|\le L\) fit in a cylinder of radius \(M/(\delta R)\) and height \(2L\). By volume preservation their labels have volume at most \(2\pi L(M/(\delta R))^2\).
2. For the other labels, \(|Z_R-Z_\sigma|\ge L-d\). Cauchy–Schwarz along each trajectory, followed by volume preservation at each time, gives
   \[
   \int_A |Z_R-Z_\sigma|^2\,da
   \le (R-\sigma)\int_\sigma^R\int_A |u^z(F_t(a),-t)|^2\,da\,dt
   \le E(R-\sigma)^2 .
   \]
   Only the **endpoint** displacement is needed; there is no assumption that a trajectory stays inside the cylinder.

Adding gives the requested bound, at every observation time:
\[
 |A|\le \frac{E(R-\sigma)^2}{(L-d)^2}
       +2\pi L\left(\frac M{\delta R}\right)^2 .
\]
Taking \(L=R^{3/2}\) makes both terms tend to zero. The compiled proof instead uses \(L=d+R^{4/3}\), giving \(O(R^{-2/3})\). If \(q\) were nonzero at an off-axis point, continuity would put a ball of positive volume in some such \(A\). Thus \(\omega=0\) off the axis and, by continuity, on it. Each component of \(u(\cdot,-\sigma)\) is then harmonic. Its mean over a ball of radius \(H\) is bounded in absolute value by \(|B_H|^{-1/2}\sqrt E\); the mean-value property and \(H\to\infty\) give \(u(\cdot,-\sigma)=0\). This holds for every \(\sigma>0\).

**Lean record.** The exact helper proofs are in the successful blocks of turns 3, 6, and 7, in `Problem.AncientAxis`. Turn 7 proves `bounded_initial_angular_momentum`, `torque_free_leg`, `rescaled_angular_momentum`, and `limit_has_no_swirl_of_transport`. Turn 6 proves `cylinder_volume`, `pulled_slice_energy`, `axial_displacement_action`, `ancestor_packet_bound`, and `mass_zero_of_ancestor_bounds`. Its final compiled theorem is below. Here `CylSpace` is `ℂ × ℝ`, positive `t` denotes backward time, and the pushforward domination allows the label measure to be volume restricted to \(A\).

```lean
theorem no_ancient_packet {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {σ d E M δ : ℝ}
    (hσ : 0 < σ) (hd : 0 ≤ d) (hE : 0 ≤ E) (hM : 0 ≤ M) (hδ : 0 < δ)
    (F : ℝ → Y → CylSpace) (W : ℝ → CylSpace → ℝ) (q : Y → ℝ)
    (hF : ∀ t ≥ σ, Measurable (F t))
    (hdom : ∀ t ≥ σ, Measure.map (F t) μ ≤ volume)
    (hW : ∀ t ≥ σ, Measurable (W t))
    (henergy : ∀ t ≥ σ, Integrable (fun x => W t x ^ 2) ∧ (∫ x, W t x ^ 2) ≤ E)
    (hmw : Measurable (fun k : Y × ℝ => W k.2 (F k.2 k.1)))
    (cw : ∀ y, ContinuousOn (fun t => W t (F t y)) (Ici σ))
    (hv : ∀ y t, σ ≤ t → HasDerivAt (fun s => (F s y).2) (W t (F t y)) t)
    (hq : ∀ᵐ y ∂μ, δ ≤ |q y|) (hz : ∀ᵐ y ∂μ, |(F σ y).2| ≤ d)
    (hω : ∀ R > σ, ∀ᵐ y ∂μ, ‖(F R y).1‖ * |q y| ≤ M / R) :
    μ.real univ = 0 := by
  apply mass_zero_of_ancestor_bounds (C := 2 * Real.pi * (M / δ) ^ 2)
    ENNReal.toReal_nonneg hd hσ.le hE (by positivity)
  intro R hR L hL
  have hsub : uIcc σ R ⊆ Ici σ := by
    rw [uIcc_of_le hR.le]
    exact fun _ ht => ht.1
  have ha := axial_displacement_action μ hR
    (w := fun y t => W t (F t y)) (z := fun y t => (F t y).2)
    hmw (hF σ le_rfl).snd (hF R hR.le).snd
    (fun y => (cw y).mono hsub) (fun y t ht => hv y t (hsub ht))
    (fun t ht => pulled_slice_energy (hF t ht.1) (hdom t ht.1)
      (hW t ht.1) (henergy t ht.1).1 (henergy t ht.1).2)
  have hb := ancestor_packet_bound μ (hF R hR.le) (hdom R hR.le)
    hδ (hσ.trans hR) hM hL hd hq (hω R hR) hz ha.1 ha.2
  calc
    μ.real univ ≤ _ := hb
    _ = _ := by ring_nf
```

**What remains open in this attack:** the exclusion applies to time-dependent limits, not just stationary profiles, but it does not extract a **nonzero** smooth limit at the energy-preserving scale from a putative singular branch. Nor does `AdmissibleInit` impose axisymmetry or a Type-I vorticity bound. The volume estimate therefore rules out the proposed limit, not singularity for the data quantified over by `P`.
