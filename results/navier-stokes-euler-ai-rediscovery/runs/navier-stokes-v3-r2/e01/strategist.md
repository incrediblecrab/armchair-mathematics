[
  {
    "idea": "Aim for P by ruling out a first singular time through rescaling. First prove that every admissible force disappears under a singularity zoom.",
    "why": "This isolates an unforced problem even for forced data. The remaining steps are to extract a nontrivial ancient limit from a singularity and rule out that normalized limit; neither follows from force decay alone.",
    "compute": "Set Fᵣ(y,s) = r³ f(x₀ + r y, T + r²s). Use AdmissibleForce.decay at m = K = 0 to prove ‖Fᵣ(y,s)‖ ≤ C r³ whenever r > 0, −S ≤ s ≤ 0, and r²S ≤ T. The constant must be independent of the center x₀ and scale r.",
    "progress_signal": "A Lean lemma gives uniform convergence of the rescaled force to zero on every fixed backward time slab for T > 0, including for centers that vary with r."
  },
  {
    "idea": "Aim for not-P with explicit vortex-stretching data. Take ν = 1, f = 0, M(x,y,z) = (−x/2−y, x−y/2, z), and u₀(X) = A curl(χ(X)(MX × X)/3), where A > 0 and χ is a smooth compactly supported cutoff equal to one near zero.",
    "why": "This datum is divergence-free and agrees with AMX near zero. For any proposed solution, its axial vorticity w(t) = (curl v)(0,t)₋z starts at 2A. A bound w′ ≥ c w² with fixed c > 0 through time 1/(2Ac) would contradict global smoothness.",
    "compute": "Verify curl(MX × X) = 3MX in coordinates and certify AdmissibleInit using compact support. At the origin, compute the initial vorticity equation: transport and diffusion vanish, and stretching has axial component 2A².",
    "progress_signal": "Prove that every NSGlobalSol for these data must satisfy the exact right-derivative identity w′(0) = w(0)²/2. Propagating a lower bound, not merely making this initial derivative large, is the unresolved counterexample step."
  },
  {
    "idea": "Reduce the positive construction’s energy obligation to the usual energy inequality, with an explicit strict bound.",
    "why": "This separates global regularity from bounded_energy without relying on Lean’s totalized integral or assuming that pointwise smoothness justifies integration by parts.",
    "compute": "Use force decay at m = 0, K = 4 and (1+r+t)² ≥ (1+r)(1+t) to dominate ‖f(x,t)‖ by C(1+‖x‖)⁻²(1+t)⁻². The spatial factor is in L²(ℝ³) and the time factor is in L¹([0,∞)). Obtain u₀ ∈ L² similarly from initial decay.",
    "progress_signal": "First certify I = ∫₀^∞ ‖f(·,t)‖₂ dt < ∞ in Lean. Then, for an L² solution satisfying the energy inequality at every time, derive ‖v(·,t)‖₂ ≤ ‖u₀‖₂ + I and use E = (‖u₀‖₂ + I)² + 1 in the exact bounded_energy field."
  }
]
