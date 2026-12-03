{
  "action": "synth",
  "reason": "The dyadic lower bound rules out bounded exact section roots, but it does not rule out convergence of vectors in their graphs. Combine the graph construction with the compression certificate. This targets the binary example; neither Lean theorem is proved.",
  "direction": "P",
  "hypothesis": {
    "idea": "Choose dyadic graph cuts for which one projected vector converges in norm to a nonzero limit, while a fixed vector retains positive distance from the cuts.",
    "why": "In companion coordinates, let G_N project orthogonally onto the graph of a section root, tensored with the identity on the tail. This graph is invariant for the truncated companion C_N, so ‖(I−G_N)CG_N‖ ≤ ‖C−C_N‖ → 0. If G_N e → x ≠ 0 and liminf ‖(I−G_N)f‖ > 0, a weak subsequential limit of (I−G_N)f pairs positively with f and annihilates every Cᵏx. No bounded limiting root is needed.",
    "compute": "For each root X_N, compute G_N = V_N(I+X_N*X_N)⁻¹V_N* with V_N v = (X_N v,v). Compare successive dyadic cuts on fixed finite-support probes e,f. Seek a subsequence with a summable bound on ‖(G_next−G_N)e‖ and uniform positive lower bounds on ‖G_N e‖ and ‖(I−G_N)f‖. The summable estimate, not finite numerical overlap, is the proof target."
  }
}
