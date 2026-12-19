{
  "action": "deepen",
  "reason": "Test the full fractional condition on the tight graphs already catalogued before generating larger ones. Pair coverage rules out one obstruction; it does not show that a single distribution gives every vertex marginal 3/8.",
  "hypothesis": {
    "idea": "Some catalogued connected tight graph has the constant 3/8 vector outside the convex hull of its maximum independent sets.",
    "why": "In a tight graph, marginals of at least 3/8 force expected set size at least 3n/8 = α(G). Thus every sampled set must be maximum and every marginal must equal 3/8. Convex-hull membership is therefore an exact test of the conjectured extension, not a proxy.",
    "compute": "For each catalogued connected tight graph, enumerate its maximum sets M and solve the rational feasibility system λ_M ≥ 0, Σ_M λ_M = 1, Σ_{M containing v} λ_M = 3/8 for every v. Retain feasible distributions without restricting their denominators. If infeasible, extract an integer separator a with 8 max_M a(M) < 3Σ_v a(v). Shift a by a constant to make it nonnegative; tightness preserves the inequality. Set w(v) = a(v) + 1 + Σ_u a(u), so every maximum-weight independent set has maximum cardinality. Report the edge list, verify planarity, triangle-freeness and maximum degree, and independently compute W = max_I w(I) to certify 8W < 3Σ_v w(v)."
  }
}
