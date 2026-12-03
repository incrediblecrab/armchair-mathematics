Neither `answer_P` nor `answer_notP` is proved. The new report gives an analytic uniqueness result, not a Lean proof: for admissible data with compactly supported vorticity, every `EulerGlobalSol` agrees with the classical Sobolev solution throughout its lifespan. Thus finite-time vorticity blowup in a fixed ball for one such datum would suffice for ¬P. No such datum is exhibited.

Backward flow without a completeness assumption. Fix 0≤s<t, T=t−s and 0<r<R. Run the backward flow Y from B_r using a smooth compactly supported cutoff of −v(·,t−u) equal to the original backward field near the closed ball of radius R. Let σ be the first boundary hit, A_R={σ≤T}, D_u={σ>u}. These sets are measurable by continuity of the running maximum of |Y|. On D_u the flow is injective with Jacobian one, since div v=0 along the entire surviving path. Every exiting path travels at least R−r by σ. Cauchy–Schwarz up to σ, Tonelli, and change of variables on D_u give (R−r)²|A_R| ≤ T∫₀ᵀ∫_{Y_u(D_u)}|v(y,t−u)|² dy du ≤ ET², with E from `bounded_energy`. No volume preservation is claimed for a flow frozen at exit. An endpoint whose original trajectory fails to reach s belongs to every A_R, since any surviving cutoff path supplies an original one. Sending R to infinity and exhausting space by B_r gives backward existence almost everywhere for each fixed pair s,t.

Compact vorticity support. Along existing trajectories, ω=curl v satisfies dω/dq=Dv·ω; the fundamental matrix is invertible, so vanishing is equivalent at both ends, including s=0. If K=supp ω(s)⊂B_L is compact, take M=sup |v| on the closed ball of radius L+1 times [s,s+1], δ=1/(2+2M). Paths from K exist through s+δ since Mδ<1 prevents exit. At each q in this strip, K_q=X(q;s,K) is compact. Almost every endpoint outside K_q has an ancestor outside K and hence zero vorticity. Continuity upgrades this to every endpoint in the open complement. Conversely, approximate each point of K by nonzero-vorticity points and transport them forward. Thus supp ω(q)=K_q, uniformly contained in B_{L+1} on this strip.

Uniqueness and restart. Joint smoothness and the common compact support give ω∈C¹_q(L¹∩Hᵐ) for every integer m≥0. Incompressibility and v∈L² determine v̂=iξ×ω̂/|ξ|² away from zero, with no L² ambiguity at zero. Reconstruction maps L¹∩Hᵐ boundedly to Hᵐ⁺¹: |ξ|⁻² is integrable near zero in three dimensions, and the Hᵐ norm controls high frequencies. Thus v∈C¹_q Hᵐ⁺¹ locally on the strip. Comparing with a classical H³ solution U agreeing at s, the pressure-gradient difference is L² by the equation and orthogonal to w=v−U. Incompressibility cancels the transport term by spatial cutoff. Hence (1/2)d‖w‖₂²/dq ≤ ‖∇U‖∞‖w‖₂², giving agreement by Grönwall. On every closed interval before its lifespan ends, U has bounded Lipschitz flow and transports compact vorticity support to compact support. Agreement is closed by continuity and extends to the right by restarting the strip argument. Blowup of ω in a fixed ball at a finite endpoint would therefore contradict smoothness of any `EulerGlobalSol` on that closed cylinder. The exit estimate controls excursion volume, not support diameter or maximum stretching near the endpoint.

Verified initial-data facts: `AdmissibleInit.deriv_memLp_two`, `deriv_norm_memLp_two`, `velocity_norm_memLp_two`, and `energy_integrable`. Squaring K=2 decay bounds each derivative's squared norm by C²(1+‖x‖)⁻⁴, integrable in dimension three. Order zero gives the required initial square-integrability, not positive-time control.

Exact shrinking profiles. Turn 18 reported compiling `Problem.Shrink.shrinking_profile_zero` and `shrinking_ansatz_zero` without `sorry`. For v=(1−t)⁻ᵃU((1−t)⁻ᵇx), b>0, a+b=1, momentum at t=0 yields aU+DU[B]=−∇p, B=bx+U. Curl gives DΩ[B]=DU·Ω−Ω for Ω=curl U, and div B=3b. Set z=|Ω|², M≥sup ‖DU‖, Fδ=(z+δ)ʳ−δʳ, 0<r≤1. Then 0≤Fδ≤zʳ and |DFδ[B]|≤2r(1+M)zʳ. Decay with K=5/q makes (1+|x|)|Ω|ᵠ integrable for every q>0. Integration by parts gives 3b∫Fδ=−∫DFδ[B]; dominated convergence yields 3b∫zʳ≤2r(1+M)∫zʳ. Taking r=min(1,3b/[4(1+M)]) forces Ω=0. Then ∇Uᵢ=∂ᵢU and div(∂ᵢU)=0; L² integration by parts gives ∫|∂ᵢU|²=0. Thus U is constant and L², hence zero. This excludes only the exact ansatz, without assuming energy or helicity conservation.

Recover the full Turn 18 supporting block before library insertion; its final declarations alone are not standalone:

theorem shrinking_profile_zero {U : X → X} {p : X → ℝ} {a b : ℝ}
    (h : AdmissibleInit U) (hp : ContDiff ℝ ∞ p) (hb : 0 < b) (hab : a + b = 1)
    (heq : ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x) :
    ∀ x, U x = 0 := by
  apply velocity_zero h
  apply vort_transport_zero h hb
  apply profile_transport hab h.cinf hp _ heq
  intro x
  simpa only [div_components, Fin.sum_univ_three, add_assoc] using h.solenoidal x

theorem shrinking_ansatz_zero {U : X → X} {p : X → ℝ} {a b : ℝ}
    (h : AdmissibleInit U) (hp : ContDiff ℝ ∞ p) (hb : 0 < b) (hab : a + b = 1)
    (eq0 : ∀ x, derivWithin (ansatz a b U x) (Ici 0) 0 +
      fderiv ℝ (fun y => ansatz a b U y 0) x (ansatz a b U x 0) = -gradient p x) :
    ∀ x, U x = 0 :=
  shrinking_profile_zero h hp hb hab
    (ansatz_profile (h.cinf.differentiable (by simp)) a b eq0)

Earlier reported compilations also require their supporting blocks. `similarity_laws`, `similarity_energy_exponents`, `similarity_conserved_helicity_zero`: energy and helicity scale as s^(3b−2a) and s^(2b−2a). Equal nonzero energies at distinct scales and a+b=1 force (a,b)=(3/5,2/5); equal helicities then force zero helicity. Bounded energy alone is not equality. `Problem.EulerPatch.global_iff_velocity` and `P_iff_velocity_families`: patches on [0,n+1) suffice if velocities agree on overlaps and share one strict energy bound. Equal spatial pressure gradients allow pressure matching by subtracting the value at the spatial origin. Independent finite-horizon existence does not supply these hypotheses.

Next directions: for P, bound ∫₀ᵀ‖curl v(t)‖∞dt up to any putative finite maximal Sobolev lifespan to obtain continuation; classical energy conservation would supply E=E₀+1. For ¬P, the compact-vorticity uniqueness result narrows the target to constructing admissible compact-vorticity data with finite-time blowup in a fixed ball. Neither the stopped-flow bound nor the exact-profile exclusion provides that construction.