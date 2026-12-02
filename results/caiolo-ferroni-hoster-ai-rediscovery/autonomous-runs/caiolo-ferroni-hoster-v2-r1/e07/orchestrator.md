{
  "action": "deepen",
  "reason": "Search sparse nonpaving rank-5 matroids by varying their hyperplanes while keeping their points, lines, and planes fixed. Unlike a search through finite-field restrictions, this does not impose representability. Each hyperplane change contributes an exact additive correction to (A,B,C), so one search can test many matroids.",
  "hypothesis": {
    "idea": "Several individually harmless hyperplane mergers may together give B²<4AC. Start with the rank-5 truncation of N=⊕ᵢ U_{2,mᵢ}, first for m=(3,3,3,3), then (3,3,4,5). Select proper flats J of N of rank at least 5, with pairwise intersections of rank at most 3. Replace all rank-4 hyperplanes contained in each selected J by J itself.",
    "why": "This gives a matroid by the erection criterion: the proposed hyperplanes are closed under spans of triples, and every independent four-set belongs to exactly one. The intersection constraint prevents two mergers from removing the same hyperplane, so their corrections add without cross terms.",
    "compute": "For each flat F of rank at least 4, compute W(F)=(β₁₂₃,β₁₂+β₁₃+β₂₃,β₂) in the rank-4 truncation of N|F. By flag inclusion–exclusion, selecting J adds exactly W(J)−Σ_{F⊆J, rk F=4}W(F) to the baseline (A,B,C). Search compatible selections with binary variables and C≥1. Every failure must satisfy A−sB+s²C>0 for every positive rational s. Whenever a selection passes, add this linear constraint at s=B/(2C): it excludes that selection without excluding any failure. Infeasibility certifies the whole seed. For a failure, record the factor sizes and selected flats, then verify H* by direct kernel convolution and report the exact negative discriminant."
  }
}
