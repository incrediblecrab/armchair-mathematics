{
  "action": "swarm",
  "reason": "For a fixed finite odd girth g, the strongest test is k=(g-3)/2, since the claimed bound decreases with k. Grötzsch’s theorem rules out k=1, so g=7 is the first target. Search with nonuniform vertex weights: |V|/α(G) can miss a counterexample.",
  "hypothesis": {
    "idea": "Test three sources of overlapping odd-cycle constraints: small planar graphs of odd girth 7 including those with 4-faces, nonuniform subdivisions of planar triangulations, and quadrangulated patches bounded by odd cycles.",
    "why": "Each odd cycle alone satisfies the bound. The question is whether several cycles constrain the same high-weight vertices enough to force a violation.",
    "compute": "For each candidate, verify planarity and compute its actual odd girth g. Use the fractional-coloring dual to seek nonnegative integer vertex weights of total W. Compute the maximum independent-set weight A exactly and retain only kW>(2k+1)A. Report the edge list, weights, and a reproducible certificate for A: in any (a:b)-coloring, summing weights over the a color classes gives bW≤aA."
  }
}
