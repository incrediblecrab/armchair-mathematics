{
  "reduction": "Neither `answer_P` nor `answer_notP` is proved in Lean. Analytically, one can exclude every exact shrinking power-law profile with a fixed center and a fixed nonzero divergence-free Schwartz shape, not just the rotating profile in the log. Work at viscosity 1 and write s = T−t at a putative first finite maximal time of the Fourier-mild branch. The restart bound requires liminf √s W(v(t)) ≥ √(e/2)/4, so finite ∫₀ᵀ W(v(t))² dt would rule out T. Failure to continue this branch alone would not prove `¬P`.",
  "extreme_profiles": "Let λ = 1/s grow and set v(x,t) = λᵃ U(λᵇ(x−x₀)), with a,b > 0. Write E_U = ∫|U|² and D_U = ∫|∇U|². Then W = λᵃ W(U), energy is λ^(2a−3b) E_U, and dissipation is λ^(2a−b) D_U. The closest fixed shape to the restart threshold has a = b = 1/2: W² grows like 1/s while dissipation grows only like 1/√s, which is integrable. It is the momentum equation, not the energy bound, that excludes this shape. The exclusion does not require the force to vanish.",
  "families": [
    {
      "idea": "Use the energy identity to select the only possible spatial shrinking rate.",
      "why": "For an exact Schwartz shape, integration by parts is justified: the equation makes ∇p rapidly decreasing on each time slice. This does not assume an energy identity for arbitrary `NSGlobalSol` witnesses.",
      "compute": "The force work satisfies |∫v·f| ≤ ‖f‖∞ ‖U‖₁ s^(3b−a). Substitution into E′ = −2D + 2∫v·f gives (3b−2a) E_U s^(2b−1) = 2D_U + O(s^(a+2b)).",
      "progress_signal": "For nonzero U the right side has a strictly positive finite limit. Thus b = 1/2 and a < 3/4; the restart bound further requires a ≥ 1/2."
    },
    {
      "idea": "Separate the time powers in the vorticity equation when b = 1/2 but a ≠ 1/2.",
      "why": "Taking curl removes pressure, and admissibility bounds curl f uniformly. Two distinct divergent powers with fixed coefficients cannot sum to a bounded function.",
      "compute": "At x = x₀+√s y the powers are s^(−a−3/2) multiplying curl L and s^(−2a−1) multiplying curl((U·∇)U), where L = aU + (y·∇)U/2 − ΔU. Both coefficients must vanish. L is also divergence-free and Schwartz, hence L = 0. Along each Fourier ray this gives r∂ᵣÛ = (2a−3+2r²)Û.",
      "progress_signal": "A nonzero ray would grow as r^(2a−3) exp(r²), contradicting Schwartz decay. Only the balanced case a = b = 1/2 remains."
    },
    {
      "idea": "Exclude the balanced shape by comparing a maximum principle with an exact pressure moment.",
      "why": "Put R = (U+y·∇U)/2 + (U·∇)U − ΔU. The exact profile requires curl f = s⁻² curl R in rescaled coordinates, so admissibility forces R = −∇Q. Since ∇Q is Schwartz, Q can be normalized to decay rapidly.",
      "compute": "Set H = Q + |U|²/2 + y·U/2. The stationary equation gives −ΔH + (U+y/2)·∇H = −|curl U|². Since H tends to zero, the maximum principle gives H ≤ 0. But testing ΔQ = −∑ᵢⱼ ∂ᵢ∂ⱼ(UᵢUⱼ) against |y|²/6 gives ∫Q = −E_U/3. Incompressibility gives ∫y·U = 0, hence ∫H = E_U/6.",
      "progress_signal": "The signs contradict each other for every nonzero U. Equivalently, every such balanced shape requires ‖curl f(t)‖∞ = c(U)s⁻² with c(U) > 0, incompatible with admissibility."
    },
    {
      "idea": "Extend the stationary obstruction to limits of evolving profiles without assuming an exact ansatz.",
      "why": "The curl test is local and needs only three spatial derivatives; no convergence of the rescaled pressure or global energy is needed.",
      "compute": "Set τ = −log s and V(y,τ) = √s v(x₀+√s y,T−s). Exactly ∂τ curl V + curl R(V) = s²(curl f)(x₀+√s y,T−s). For any C³_loc-compact set K of nonzero divergence-free Schwartz profiles, the preceding exclusion and compactness give a finite ball B and δ > 0 with inf_{U∈K} sup_B |curl R(U)| ≥ δ.",
      "progress_signal": "Thus a singular zoom cannot both approach such a profile in C³_loc and have ∂τ curl V tend to zero locally along the same sequence. What is missing is a reason every finite obstruction must admit such a sequence: the energy estimate does not enforce stationarity, a rapidly decaying limit, or concentration at a single scale."
    }
  ]
}
