[
  {
    "idea": "Toward P: control enstrophy by the thickness of regions with two positive strain eigenvalues, rather than by a small velocity component. Write S = sym ∇u and V = max(λ₂(S),0), with eigenvalues in increasing order.",
    "why": "The integrated strain identity has nonlinear term −4∫det S ≤ 2∫V|S|². If a layer of V has height h and every line parallel to some direction meets it in length at most d, its contribution to ∫V|S|² is at most hd‖S‖₂‖∇S‖₂. Different layers can use different directions. Thus square-integrability in time of the sum of the height-times-thickness bounds would permit viscous absorption and H¹ continuation.",
    "compute": "Prove the trace-free matrix inequality first. Then prove the layer estimate by integrating the one-dimensional inequality sup |g|² ≤ ‖g‖₂‖g′‖₂ over parallel lines. Apply it to dyadic level sets of V and retain the force term 2∫S:sym ∇f in the enstrophy identity.",
    "progress_signal": "Obtain a conditional continuation lemma with Gronwall coefficient ν⁻¹(Σ hⱼdⱼ)². A concrete test is a single layer at time T−s of height s⁻¹ and thickness √s/|log s|ᵞ: its coefficient is integrable for γ > 1/2. The missing step toward P is to bound the actual strain layers along the flow."
  },
  {
    "idea": "Toward not-P: test one explicit unforced datum at ν = 1. Set Bx = (−x₂, x₁−x₂, x₃) and u₀ = 100 curl(e^(−|x|²)((Bx) × x)/3). This is a divergence-free Schwartz field with a stretching vortex at the origin.",
    "why": "Oddness pins the origin, and half-turn symmetry about the third axis keeps its vorticity axial on the local strong solution. For W(t) = ω₃(0,t) and a(t) = ∂₃u₃(0,t), the exact equation is W′ = aW + Δω₃(0,t). The candidate starts with W = 200, a = 100 and Δω₃ = −10000/3, hence W′/W² = 5/12. Keeping that ratio at least 1/4 would force breakdown by t = 1/50.",
    "compute": "Verify admissibility and the three initial jets symbolically. Then compute the first nonlocal test, (W′/W²)′ at zero: use a′ = Δa − a² − ∂₃₃p at the origin and −Δp = tr((∇u)²). For this datum the pressure Hessian reduces to Gaussian radial moments and spherical polynomial averages.",
    "progress_signal": "An exact initial drift tests whether pressure reinforces or erodes the proposed lower bound for this fixed datum. Initial growth is not a counterexample: the remaining obligations are a lower bound through the predicted breakdown time and comparison of any putative NSGlobalSol with the local strong solution before breakdown."
  },
  {
    "idea": "Exact reduction: prove P equivalent to its restriction to ν = 1 and ‖u₀‖₂ + ∫₀∞ ‖f(·,t)‖₂ dt ≤ 1.",
    "why": "For b > 0 set w(y,s) = (b/ν)v(by,b²s/ν), q(y,s) = (b/ν)²p(by,b²s/ν), and g(y,s) = (b³/ν²)f(by,b²s/ν). The transformed viscosity is one, and both terms in the data budget acquire the same factor 1/(ν√b). Choosing b large normalizes the budget without making any critical norm small.",
    "compute": "First prove initial L² finiteness from decay at m = 0 and time-integrability of the force norm from force_slice_L2_bound and dominated convergence for slice measurability. Check the two norm scaling identities in Lean. Then transport admissibility and NSGlobalSol in both directions, using that the dilation maps the closed time half-space onto itself for derivatives at t = 0.",
    "progress_signal": "The first deliverable is a Lean lemma selecting b for each admissible input; the full deliverable is the equivalence with the normalized proposition. It transfers both solutions and counterexamples without asserting that small kinetic energy controls regularity."
  }
]
