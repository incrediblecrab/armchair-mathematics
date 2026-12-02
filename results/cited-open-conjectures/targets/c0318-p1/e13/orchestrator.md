{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the ten-vertex window bound does not cover families in which some pairs meet only at a remote ear. This extension has an exact gain formula and can be tested without enumerating all triangulations.",
  "hypothesis": {
    "idea": "Fix a window of w=9 or 10 vertices and an ear e on three vertices outside it. Choose a pairwise-intersecting set A of nonempty window traces. Take every triangulation with trace in A, and retain every e-star member whose trace meets every trace in A.",
    "why": "Two retained star members share e; every other pair shares a window chord. Let N(A) contain every trace disjoint from at least one trace in A, including the empty trace when A is nonempty. Deleting the tip of e preserves the window trace. Thus, with q=n−w, the exact gain over the ear star is G=Σ_{a∈A}[W_{r(a)}(q)−W_{r(a)}(q−1)]−Σ_{b∈N(A)}W_{r(b)}(q−1).",
    "compute": "Search first at n=16, then in the large-n limit. Branch on mutually intersecting traces, charging each newly added neighbor in N(A) only once. For the limiting search use L(a)=(r(a)+1)2^{r(a)}: a positive score 3Σ_A L−Σ_{N(A)} L guarantees positive finite gain eventually. For any hit, output the trace masks, an explicit finite n, and the exact integer G>0; a limiting score alone is not a certificate."
  }
}
