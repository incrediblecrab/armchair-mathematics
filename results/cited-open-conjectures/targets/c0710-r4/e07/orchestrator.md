{
  "action": "deepen",
  "reason": "A single short-block search can test N=55–57 together. For 13 hit indices h₁<⋯<h₁₃ in 57 terms, the three spans h₅−h₁, h₉−h₅ and h₁₃−h₉ sum to at most 56. At least one therefore contains five hits in a span of at most 18.",
  "hypothesis": {
    "idea": "Every surviving 13-hit mask contains a short five-hit pattern whose rational progressions can be classified exactly and cannot extend to 13 hits.",
    "why": "After translation there are only C(18,4)=3,060 candidate patterns before reflection or sieving. A complete classification of one pattern tests every mask containing it, including masks where the pattern is not at an endpoint.",
    "compute": "Enumerate surviving length-57 masks and tabulate their five-hit patterns of span ≤18. Prioritize patterns covering the most masks for which an exact rational-point list is available or provable. Normalize the first positive square of each pattern to 1, giving terms 1+dt with rational t>0. For every certified t, orientation and placement, count rational squares across all 57 terms. Clear denominators by a common square to certify any count ≥13 against the benchmark of 12. Record mask-to-certificate coverage; leave incomplete point lists unresolved."
  }
}
