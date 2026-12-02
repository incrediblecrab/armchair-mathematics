{
  "action": "deepen",
  "reason": "The parity search varied which gains were present, but every retained edge still carried at least m gains. Mixing single-gain and full-gain edges changes their relative densities as m grows and admits an exact search over all m, not just numerical samples.",
  "hypothesis": {
    "idea": "Use the coordinate columns e_i and, on each pair ij, either no column, only e_i−e_j, or all e_i−ζ^a e_j for ζ of order m≥2. Start at rank 7 with all 1,044 unlabeled choices of the full-edge graph and its complement single-gain. Then allow missing edges and test rank-9 patterns where dense single-gain and full-gain subgraphs overlap.",
    "why": "On a nonzero flat block, a full edge is compatible with every assignment of vertex phases, but a single-gain edge survives only when its endpoint phases agree. Thus changing m alters block connectivity, while only the equality partition of the phases is needed for counting.",
    "compute": "Compute K⁻¹ from the bottom and then H*=K⁻¹B. Descending to a subflat, vertices leaving the zero set form new nonzero blocks. For each such block, a specified equality partition into k classes has (m−1)(m−2)⋯(m−k+1) phase assignments modulo common shift; retain it exactly when the compatible graph is connected. Existing nonzero blocks refine into connected blocks with inherited phases and no new multiplicity. This gives Γ symbolically in m. At rank 7 isolate the real roots of its cubic discriminant and test the integer ranges where it is negative; at rank 9 use exact Sturm counts. Confirm any failure at a specific graph and integer m by independent Möbius convolution on its actual flats."
  }
}
