{
  "action": "deepen",
  "reason": "At n=10, split on whether the family contains a third fan. This replaces separate optimizations for every exact fan set with one reusable cover and a small matching problem for each triple type.",
  "hypothesis": {
    "idea": "The 1,420 nonfans admit a fractional cover of cost 427 by cliques of pairwise chord-disjoint triangulations. This would bound every intersecting family with at most two fans by 429. Families with three or more fans can be bounded separately by matchings.",
    "why": "Each ear occurs in 429 triangulations, exactly two of them fans. Thus the nonfans have 10·427 ear incidences, and a disjointness clique uses each ear at most once. A cost-427 cover must therefore cover each nonfan exactly once and use only cliques whose ear tips partition the decagon. For the other case, any three selected fans have nonadjacent apices. Meeting all three fans is equivalent to avoiding the ears at those apices, leaving exactly 1430−3·429+3·132−42=497 triangulations. Just 68 vertex-disjoint pairs of chord-disjoint triangulations reduce that upper bound to 429.",
    "compute": "Enumerate ear-complete nonfan cliques by branching on an uncovered tip and rejecting chord overlaps. Solve the exact cover equations on dihedral orbits; retain representative chord masks, integer weights and denominator. For each dihedral type of independent apex triple, exhibit 68 disjointness edges with distinct endpoints among its 497 survivors. If the common cover is infeasible, condition the search on the exact zero-, one- or two-fan set rather than treating LP failure as evidence of a counterexample. Verify any size-430 witness directly on its distinct seven-chord masks."
  }
}
