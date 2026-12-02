[
  {
    "idea": "A counterexample may be covered by two chord stars, with neither star taken in full.",
    "why": "Within each star, intersection is automatic. Across the two stars, different pairs can use unrelated chords anywhere in the polygon. This tests all ways of mixing the two stars, not just outsiders containing two of three designated chords.",
    "compute": "For n=10,11,12, enumerate chord pairs a,b up to dihedral symmetry, skipping pairs with |S_a ∪ S_b| ≤ C_{n-3}. Build the bipartite graph between S_a minus S_b and S_b minus S_a, joining triangulations exactly when their full chord masks are disjoint. By König's theorem the exact maximum inside the union is |S_a ∪ S_b| minus the maximum matching size. Common star members can always be included.",
    "progress_signal": "A matching of size |S_a ∪ S_b|−C_{n-3} rules out that pair immediately. If a maximum matching is smaller, output the union minus a corresponding minimum vertex cover: this is an explicit intersecting family, with its exact size."
  },
  {
    "idea": "A counterexample with no preferred ear may be a union of short rotation orbits.",
    "why": "Invariance under a proper rotation allows the witnessing chord to change with the relative rotation of two members. Unlike invariance under a one-vertex shift, it does not automatically put a triangulation together with a chord-disjoint copy.",
    "compute": "Test (n, rotation step)=(8,4),(9,3),(10,2). Enumerate triangulations as full chord masks and discard each orbit containing a disjoint pair. Join two surviving orbits when every cross-orbit pair intersects. Search this graph for a clique of weight at least C_{n-3}+1, weighting each orbit by its actual cardinality. The largest proposed instance starts with only 1,430 triangulations.",
    "progress_signal": "Orbit representatives and the rotation step specify the entire witness. Expand the distinct rotations, verify every pair by bitwise intersection, and sum the orbit sizes. An exact clique upper bound at or below the star rules out that symmetry only."
  },
  {
    "idea": "Several separated chord gadgets may beat the star by letting an inconclusive block pass the intersection decision to the next block.",
    "why": "Use pairwise-intersecting local generators. A block is a hit if it contains a generator, a pass if it is not a hit but meets every generator, and a failure otherwise. Accept when the first non-pass is a hit; if all blocks pass, require a reserved ear. Two accepted triangulations intersect at the earlier hit block, or at the reserved ear if neither hits. Passes need not intersect each other, so their mass can be reused rather than discarded.",
    "compute": "Use m=2 through 8 disjoint blocks of six consecutive vertices and three final vertices for the reserved ear, so n=6m+3. Enumerate collections of two to four pairwise-intersecting generators, each a noncrossing pair or triple of hexagon diagonals, requiring a crossing somewhere in their union. For each local type X=hit,pass, expand its indicator by inclusion-exclusion over required chord masks. For each noncrossing term, multiply its coefficient by the Catalan counts of the pockets cut off and record z^r for the r vertices removed from the remaining polygon; call the resulting polynomial P_X. The exact family size is obtained from P_hit·(1+P_pass+⋯+P_pass^(m−1))+z·P_pass^m by replacing each monomial z^r linearly with C_{n-r-2}. This counts the shared remaining polygon once, without assuming independent blocks.",
    "progress_signal": "Track the exact excess over C_{6m} as m varies. A positive excess certifies a counterexample using just the local generator list, m, and the evaluated count; an improving but nonpositive excess is not a witness."
  }
]
