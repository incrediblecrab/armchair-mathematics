{
  "action": "team",
  "reason": "The (10,4,29) upper bound needs no solver: avoiding a red MC₁₀ partitions each red neighbourhood into at most eight blue rank cliques in cyclic order, so red degree is at most 24. Minimum blue degree four would require 58 blue edges, but AP₄ avoidance allows at most 28+27=55. Search one vertex lower instead.",
  "hypothesis": {
    "idea": "Test (8,5,29) and (10,4,28) for a downward refutation, and (6,6,28) for an upward refutation.",
    "why": "At (8,5,29), every avoiding colouring must turn at least one edge of the explicit cycle (1,5,9,13,17,21,25,29) blue. At (6,6,28), red degree is at most 20 by the same rank argument, and AP₆ avoidance permits at most 27+26+25+24=102 blue edges. The total red degree deficit from 20 is therefore at most eight: at least 20 vertices have full red degree, and each such neighbourhood splits into four blue 5-cliques.",
    "compute": "Run three exact searches in parallel. Split (8,5,29) by the first blue edge of the displayed cycle. At (6,6,28), encode the full-degree anchor with its position free; use the 27-vertex mask only as a branching hint. At (10,4,28), reuse the exact AP₄ pruning without fixing any edges. Check each SAT mask directly on increasing tuples and retain the CNF and checked refutation for every UNSAT branch."
  }
}
