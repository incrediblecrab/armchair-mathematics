[
  {
    "idea": "Toward P: certify approximate velocities by their full momentum defect in spacetime L⁵, rather than estimating energy transfer at individual frequencies.",
    "why": "The mild Navier–Stokes bilinear operator satisfies ‖B(a,b)‖₅ ≤ Kν‖a‖₅‖b‖₅. A trial velocity w can be large: only its norm on each time interval and its defect need to be small. Certificates on every finite horizon would give global continuation by local uniqueness.",
    "compute": "Let d be the mild right-hand side evaluated at w minus w. On successive intervals Iⱼ set Wⱼ=‖w‖₅,Iⱼ and Hⱼ=‖d‖₅,Iⱼ+Kν∑ᵢ<ⱼ(2WᵢRᵢ+Rᵢ²). Check Hⱼ+Kν(2WⱼRⱼ+Rⱼ²)≤Rⱼ and 2Kν(Wⱼ+Rⱼ)<1. These are the ball and contraction tests for an error of radius Rⱼ; the sum accounts for earlier intervals. Test with g=curl(exp(−|x|²)e₃), w=A exp(−t)g, u₀=w(·,0), and f=∂ₜw−νΔw+(w·∇)w+ε exp(−t)g.",
    "progress_signal": "For fixed large A, obtain an explicit ε₀>0 certifying the entire half-line for |ε|<ε₀: w has finite spacetime L⁵ norm, so finitely many intervals suffice, and d is exactly ε times a known Stokes convolution. The unresolved step for P is producing passing trials for arbitrary data."
  },
  {
    "idea": "Toward ¬P: construct compactly supported, unforced initial data with axial compression at a stagnation point, and use distant velocity packets to control its pressure Hessian without changing any local velocity derivative.",
    "why": "Impose inversion, quarter-turn symmetry about the z-axis, and reflection in a vertical plane. At the origin, u=0 and ∇u=diag(h/2,h/2,−h), where h=−∂zu_z. Differentiating the actual momentum equation gives hₜ=h²/2+νΔh+pzz−Δp/3 there. For h initially positive, propagating hₜ/h²≥δ>0 would force finite-time breakdown.",
    "compute": "Start with a compact solenoidal core equal to (x₁/2,x₂/2,−x₃) near zero. Add disjoint symmetry copies of curl(ψe₁), with ψ a radial bump, at generic distant points close to the z-axis. For a packet with Mᵢⱼ=∫uᵢuⱼ, the axial leading term in its contribution to pzz(0) is 12(2Mzz−Mxx−Myy)/(4πR⁵), from four derivatives of the Newton kernel. This packet has Mxx=0 and Myy=Mzz>0. Bound the off-axis and finite-radius errors, then compute the initial derivative of hₜ/h² using the pressure Poisson equation.",
    "progress_signal": "Certify arbitrarily large positive hₜ(0,0) at a fixed local velocity jet, then test whether the Riccati ratio initially improves or deteriorates. Instantaneous growth is not a counterexample: the lower bound must persist, and comparison with the local strong branch must exclude every global solution in the stated class."
  },
  {
    "idea": "Formal reduction: eliminate the existential pressure by an exact symmetric-Jacobian condition on the momentum residual.",
    "why": "For R=νΔv+f−∂ₜv−(v·∇)v, the equation asks precisely for ∇p=R. On ℝ³ a symmetric spatial derivative suffices. Reconstruction along finite line segments needs no decay of R and imposes no extra boundary condition on pressure.",
    "compute": "First prove a standalone Lean lemma for a C¹ field R with self-adjoint derivative: p(x)=∫₀¹⟨R(sx),x⟩ ds has gradient R(x). In direction h, symmetry makes the differentiated integrand exactly ∂ₛ[s⟨R(sx),h⟩]. Then promote the formula to a smooth time parameter on Ici 0, using the within-time derivative in the residual at t=0.",
    "progress_signal": "A compiling slice-gradient lemma is the first independent deliverable. The full target is a Lean equivalence between ∃ p, NSGlobalSol nu u₀ f v p and the unchanged velocity conditions plus spatial symmetry of DₓR at every nonnegative time. This removes pressure from both proof searches without claiming existence."
  }
]
