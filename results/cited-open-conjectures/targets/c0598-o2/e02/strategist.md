[
  {
    "idea": "Build a 20-vertex graph around an induced C6 in which no three cycle vertices dominate.",
    "why": "A P6-free counterexample at k=6 must contain an induced C6: longer holes contain P6, and without C6 the cited long-hole bound gives c(G)≤3. Exactly 14 triples T dominate the cycle itself. For each such T, add a vertex x_T whose cycle neighborhood is the complement of T. This defeats every initial placement on the cycle without assuming it defeats mixed placements.",
    "compute": "Require rotation of the hexagon to preserve adjacency. The 14 exterior vertices have rotation orbits of sizes 2, 6, 6, giving just 17 orbits of exterior edges. Enumerate all 2^17 masks. Also test the eight variants obtained by independently keeping each size-six orbit's attachment triples or trimming them equivariantly to either nonconsecutive pair. Reject graphs with an induced P6 or a dominating triple.",
    "progress_signal": "For each survivor, compute safe robber sets R(C) for every three-cop multiset C. Start with vertices outside the cops' closed neighborhoods; repeatedly delete r from R(C) if some simultaneous move C→D has N[r] disjoint from R(D), allowing passes. A mask with zero induced P6s and every final R(C) nonempty is an exact counterexample certificate. Otherwise, count how many masks passed both filters but lost the game."
  },
  {
    "idea": "Add chords to the 26-vertex incidence graph of the projective plane of order three by filling selected neighborhoods, rather than partitioning vertices into clique rooms.",
    "why": "The starting graph already defeats three cops: their initial closed neighborhoods cover at most 15 vertices, and girth six lets each cop off the robber's vertex control at most one of its four neighbors. Filling an original neighborhood adds six chords. The question is whether overlapping fills destroy every induced P6 before they destroy evasion; cop number need not be monotone under these edits.",
    "compute": "Use points p_i and lines l_j modulo 13, with p_i adjacent to l_j iff i−j is in {0,1,3,9}. Select any subset of points and any subset of lines; make the original neighborhood of each selected vertex a clique. Enumerate point subsets up to PGL(3,3), then line subsets up to the chosen point subset's stabilizer. Apply induced-path DFS, the dominating-triple filter, and the exact safe-set test above.",
    "progress_signal": "Record which inequivalent fill patterns have zero induced P6s but no dominating triple. For a win by the robber, the two 13-bit fill masks, exhaustive zero path count, and closed safe sets suffice; the starting graph's girth argument alone does not certify the edited graph."
  },
  {
    "idea": "Search nonabelian Cayley graphs of the order-27 Heisenberg group and a bounded order-54 extension.",
    "why": "Every nonidentity generator in the order-27 group lies in a triangle, while taking two noncommuting steps in opposite orders gives distinct destinations. This offers chords and alternative robber moves without using label-disjointness or clique rooms. Translation symmetry makes the exact game inexpensive to represent.",
    "compute": "Take H=F₃³ with (a,b,c)(x,y,z)=(a+x,b+y,c+z+ay). Enumerate all 2^13 inverse-pair connection masks, retaining generating sets S and joining g to gs for s in S. Then test H×Z₂ with S invariant under conjugation by ((1,0,0),0): the nonidentity inverse pairs and singleton involution form 15 orbits, hence 2^15 masks. Start induced-path DFS at the identity and translate one cop to the identity when testing domination.",
    "progress_signal": "Separate masks rejected by a P6 witness from P6-free masks rejected by a dominating triple. Solve the remainder on translation orbits of game states. A surviving connection mask must give both zero six-vertex induced paths from the identity and a closed evasion set covering every initial placement orbit."
  }
]
