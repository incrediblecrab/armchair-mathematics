{
  "action": "deepen",
  "reason": "The only unresolved 11-gon families contain at least three fans. Five matching certificates would settle all of them, including families with four or five fans, without another orbit-peeling search.",
  "hypothesis": {
    "idea": "For each apex triple {0,2,4}, {0,2,5}, {0,2,6}, {0,3,6}, and {0,3,7}, the 1727 triangulations meeting all three fans contain at least 297 vertex-disjoint pairs of chord-disjoint triangulations.",
    "why": "These triples represent all possible gap types up to dihedral symmetry. An intersecting family must omit at least one distinct triangulation per matched pair, so 297 pairs give the sharp target bound 1727−297=1430.",
    "compute": "Enumerate the 11-gon chord masks and filter by intersection with each of the three fan masks. Greedily pair unused masks with bitwise AND zero; if fewer than 297 pairs result, run maximum-cardinality general-graph matching. Save 297 pairs per type and independently replay survivor membership, zero AND, and endpoint uniqueness. A matching shortfall is not a counterexample."
  }
}
