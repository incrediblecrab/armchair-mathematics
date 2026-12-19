{
  "action": "deepen",
  "reason": "The reported ten-cell result leaves nonmaximal edge sets open. A counterexample maximizing the positive square sum must resist every legal rewiring of a vertex, not just every change of weights. This gives linear constraints for the existing stationary-point test without assuming that adding edges increases s⁺.",
  "hypothesis": {
    "idea": "Every nonmaximal ten-cell K₄-free core is excluded by combining weight stationarity with optimality under one-vertex rewiring.",
    "why": "Maximize p over all K₄-free graphs on at most ten cells and all normalized weights, and discard zero-weight cells. With Q as in the log, stationarity gives Σ_{j∈N(i)}(AQ)ᵢⱼ=p. For any triangle-free subset T of G−i, replacing N(i) by T is legal and requires |Σ_{j∈T}(AQ)ᵢⱼ|≤p. Indeed, in the variational formula p=max_{Y⪰0}(2tr(SY)−tr(Y²)), test the rewired matrix against S₊ or its conjugate by a diagonal sign flip at i. The better witness gives p_new≥p+4wᵢ(|Σ_{j∈T}(AQ)ᵢⱼ|−p).",
    "compute": "Enumerate nonmaximal ten-cell cores up to isomorphism, reduce proper supports and already settled classes, then add all triangle-free-subset inequalities to each residual lift. Test infeasibility for p>4/9 and retain checkable rational certificates, including the core IDs. If a lift remains feasible, use its weights only as a search seed: certify a crossing with explicit integer weights, exact clique number, and a rational PSD lower witness."
  }
}
