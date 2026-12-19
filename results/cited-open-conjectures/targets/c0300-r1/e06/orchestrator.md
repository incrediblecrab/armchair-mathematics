{
  "action": "deepen",
  "reason": "The searches support the conjecture, but they have not systematically tested cubic planar graphs with no small edge cut separating two cycles. A census of these graphs tests a different case from joining patches along a few ports.",
  "hypothesis": {
    "idea": "Look for a weighted obstruction in a non-vertex-transitive, cyclically 4-edge-connected cubic plane graph, starting at orders 12–28.",
    "why": "Vertex-transitive graphs are excluded: averaging a maximum independent set over automorphisms gives every vertex marginal α(G)/n ≥ 3/8. With several vertex orbits, the unweighted bound can hold even if no distribution covers every orbit adequately. Averaging a separating weight vector over automorphisms preserves any strict violation, so one weight per orbit suffices.",
    "compute": "Enumerate simple plane triangulations on 8–16 vertices with minimum degree four and no separating triangle; take their cubic duals and verify triangle-freeness. For each non-vertex-transitive dual, seek eight independent sets covering each vertex three times as a quick exclusion. If that fails, solve the rational LP maximizing Σ_v w_v with nonnegative orbit-constant weights and Σ_{v∈I} w_v ≤ 1 for every independent set I. Do not treat failure of the eight-set test as a witness. For any LP optimum above 8/3, output the primal edge list, scale the weights to integers, and independently recompute the maximum independent-set weight A to certify 8A < 3Σ_v w_v."
  }
}
