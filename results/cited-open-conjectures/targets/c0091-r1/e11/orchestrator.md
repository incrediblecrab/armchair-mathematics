{
  "action": "deepen",
  "reason": "The four-track exclusion leaves a precise gap: a failing rung sequence on the 21 shores must use five or six tracks. A matching invariant can test that gap without a length cutoff.",
  "hypothesis": {
    "idea": "Every rung sequence between the 21 shores closes with four colours, even when all six tracks are active.",
    "why": "For a matching M of tracks, let C_M contain all legal rows (a_i,b_i) with a_i ≠ a_j on each matched pair. A rung ij maps C_M exactly onto C_M′, where M′ drops pairs touching i or j and adds ij. Indeed, each updated track has two choices for its predecessor’s first colour, enough to satisfy its one old matching inequality, even if i and j were matched together. Since M′ extends to a perfect matching, containing a perfect-matching cylinder is a persistent certificate.",
    "compute": "First test all 15 perfect-matching cylinders against every reversed right-shore order. If all intersect, any prefix containing one is safe under every continuation. From each left shore, saturate the remaining tables under all 15 rungs using the 124,432 six-track row orbits under simultaneous palette relabelling. Prune by table inclusion, not merely because a prefix closes today. Retain the word for every failed closure; verify simplicity and connectivity, then test unrestricted feasibility by the equality quotient before reporting a counterexample."
  }
}
