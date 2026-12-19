{
  "action": "deepen",
  "reason": "Test the order-23, Δ=9 branch first. It reuses the 13-vertex residual catalog. A ninth entrance cannot undo a fixed-guard cop win, but the higher degree cap can admit layouts rejected at order 22.",
  "hypothesis": {
    "idea": "Every connected P₆-free graph on 23 vertices with maximum degree 9 admits a three-cop win.",
    "why": "For a degree-9 guard g, the reported component bound forces R=G−N[g] to be connected on 13 vertices. If R has internal maximum degree at least 9, guarding that vertex leaves at most three vertices, whose components are all cop-win. Thus only catalogued residuals of internal maximum degree at most 8 that resist two cops need entrance tests.",
    "compute": "For each such R, enumerate compatible entrance-type multisets of size nine up to Aut(R), allowing repetitions. In a fold-free candidate every entrance meets R. Prune any multiset containing a previously certified fixed-g winning subcollection; do not reuse exclusions that depended on the degree-8 cap. Enforce the degree-9 bounds and test both edge choices for each entrance pair against induced P₆ witnesses. Enumerate the remaining completions. For any survivor, output an edge list, an exact induced-P₆ check, and the unrestricted three-cop game fixed point with passes and repeated positions. Count it as a counterexample only if every initial triple admits a safe robber start in the evasion set."
  }
}
