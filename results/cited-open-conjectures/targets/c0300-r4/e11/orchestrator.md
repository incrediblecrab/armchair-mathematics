{
  "action": "deepen",
  "reason": "The reported evidence favors the fractional bound. Order 27 is the first unresolved order, and every vertex-minimal candidate there has a degree-two vertex. Deleting it together with its neighbors gives an exact test on 24 vertices that detects arbitrary weight obstructions, not just subset bonuses.",
  "hypothesis": {
    "idea": "Every reduced order-27 candidate passes a three-inequality extension test. Let x have neighbors u,v and put C=G−{u,x,v}. For a random independent set of C, let A mean it misses all core neighbors of u, and B likewise for v. Seek one distribution with every core marginal at least 3/8, P(A) and P(B) both at least 3/8, and P(A∩B) at least 1/8.",
    "why": "The test is exact. In any feasible coloring, u and v are both absent whenever x is present, so their inclusion events overlap by at least 3/8+3/8−5/8=1/8. Conversely, reserve 1/8 of A∩B to select both u and v; they are nonadjacent. After splitting probability atoms as needed, extend each endpoint's selection to mass 3/8 within its own availability event. Their union then has mass at most 5/8, leaving at least 3/8 for x.",
    "compute": "Enumerate reduced order-27 candidates, choose one degree-two x per graph, and cache tests by isomorphism of the 24-core with its two marked neighbor sets. Do not require the deleted core itself to be reduced or connected. If u,v share another neighbor z, skip the LP: x can copy z in a coloring of G−x. Otherwise maximize P(A∩B) under the other constraints. For any optimum below 1/8, output the full graph and integer weights w, and verify 8 max_I w(I) < 3 sum_v w(v) by exact independent-set enumeration."
  }
}
