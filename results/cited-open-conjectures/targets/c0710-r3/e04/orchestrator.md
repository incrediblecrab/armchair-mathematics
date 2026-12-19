{
  "action": "deepen",
  "reason": "Target the first unresolved rank: 13 squares in 57 terms, versus 12 for the benchmark. If the hit indices are n₁<⋯<n₁₃, the spans n₅−n₁, n₉−n₅ and n₁₃−n₉ sum to at most 56. One is at most 18, leaving only 3,060 translated five-hit shapes to investigate, independently of q.",
  "hypothesis": {
    "idea": "Every 13-index pattern in [0,56] contains a four- or five-index subset whose certified rational solutions rule out a win.",
    "why": "The earlier slope search sampled generators. A complete solution list for even one subset rules out every pattern containing it, provided none of its slopes extends to 13 hits in 57 terms.",
    "compute": "Start with the five-hit shapes of span at most 18. Use only proved rational-point lists or certified rank-zero four-hit subcurves. For each nonconstant slope, test every 57-term window containing the seed by exact integer square tests after clearing square denominators. Return any win with (a,q), indices and roots. Otherwise forbid each fully resolved seed placement in a SAT search for 13 indices in [0,56] containing 0. Seek a checkable UNSAT certificate; if a pattern survives, use its unresolved subsets as the next targets, not as evidence of a counterexample."
  }
}
