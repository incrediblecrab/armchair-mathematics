{
  "action": "deepen",
  "reason": "Only one edge switch of seed 584 has been tested. Rewiring a whole matching can change the graph’s global connectivity without relying on another fragment construction. One successful coloring can also certify many rewirings at once.",
  "hypothesis": {
    "idea": "Take the lexicographically first perfect matching M of seed 584 whose complement F has four odd cycles. Keep F fixed and search for a replacement matching that makes the resulting simple connected cubic graph noncolorable.",
    "why": "A coloring gives an exact reuse test. At each vertex v record the matching-edge color p(v) and the set A(v) of strong colors on its two F-edges. A new matching can reuse the coloring whenever each pair uv has p(u)=p(v) and disjoint A(u), A(v). The disjointness check excludes strong-color conflicts across uv; conflicts across an F-edge remain excluded because the incident colors at its endpoints have not changed. Four odd cycles motivate the search but do not certify failure.",
    "compute": "First free the lexicographically first eight edges of M whose endpoints collectively meet all four odd cycles. Search their endpoints for a perfect matching disjoint from F that keeps the graph connected. After each successful unrestricted coloring, require the next matching to contain at least one pair incompatible with that coloring’s reuse test. If this block is exhausted, enlarge the freed set. For any UNSAT result, output F and the replacement matching as labeled edge lists, independently rebuild the six-color CNF from line-graph distances, and verify an UNSAT proof."
  }
}
