{
  "action": "extremes",
  "reason": "The unrestricted bounds through n=14 favor the conjecture. Test whether a construction first wins at large n: if every pair shares a chord within a fixed window of consecutive vertices, the search graph stays the same as n grows, and its limiting weights are exact.",
  "hypothesis": {
    "idea": "Some pairwise-intersecting collection of nonempty chord traces on r consecutive vertices has limiting density greater than 1/4, the limiting density of an ear star. A strict excess guarantees a finite counterexample.",
    "why": "Enumerate traces by triangulating the r window vertices plus one dummy vertex x, then deleting x and its incident edges and retaining only chords. Each trace occurs once: x must join every vertex on the exposed boundary. If that boundary has h vertices (the degree of x, counting sides), the trace has limiting probability h·2^(h+1−2r). Thus the large-n test is an integer-weight clique search, not an extrapolation from small polygons.",
    "compute": "Start with r=6 through 10. Discard the empty trace, join traces sharing a chord, and search for a clique with sum of weights h·2^h strictly above 2^(2r−3). For any winning clique, increase n from 15 until its exact size exceeds C_(n−3). Each trace contributes W(n,r,h)=Σ_j (−1)^j binom(h−1−j,j) C_(n−r+h−2−j), for 0≤j≤floor((h−1)/2): this excludes ears at the h−2 interior exposed vertices by inclusion-exclusion. Return the finite n, trace masks, pairwise intersection check, and exact sum of W. Equality in the limit alone is not a counterexample."
  }
}
