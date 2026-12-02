{
  "action": "deepen",
  "reason": "Use the final round to test where the rank-7 averaging argument breaks: without coordinate columns, a vertex set can be forced to zero by two distinct gains on one edge, but not by a cycle of gain-zero edges.",
  "hypothesis": {
    "idea": "On seven vertices, let each edge of K₇ carry either all gains modulo m or only gain zero, and include coordinate columns e_i only at marked vertices. Test every full-edge graph up to isomorphism, first without marks and then with inequivalent markings, for all integers m≥2 of matroid rank 7.",
    "why": "Unlike the parity families, single edges stay sparse as m grows. Unlike the all-coordinate family, a nonempty zero set is admissible exactly when it contains a mark or both endpoints of a full edge. This changes flag counts at several ranks.",
    "compute": "Enumerate flat chains from the top down. When a balanced block leaves the zero set, enumerate its phase-equality partitions: a partition into k classes has (m−1)(m−2)⋯(m−k+1) lifts modulo translation. Keep it iff the full edges and equal-phase single edges connect the block; refinements inherit its phases. Use the resulting flag counts in KH*=B to obtain each cubic Γ symbolically. Isolate discriminant zeros exactly and check integer parameters, including degree drops. Report a counterexample only with an explicit edge set, marks and m, followed by an independent Möbius-convolution polynomial and exact root count."
  }
}
