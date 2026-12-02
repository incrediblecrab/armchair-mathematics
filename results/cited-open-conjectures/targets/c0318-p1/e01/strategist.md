[
  {
    "idea": "An ear star can be enlarged by exchanging some of its members for a larger, intersecting set of outsiders.",
    "why": "Several outsiders may be disjoint from the same star members, making them cheaper to add together than separately. A two-out-of-three chord rule makes the outsiders intersect without forcing them all to contain one chord.",
    "compute": "For n=10,11 fix e=(0,2) and its star S. Enumerate noncrossing triples Q of length-2 or length-3 chords with exactly one chord crossing e; start with Q={(1,4),(4,6),(6,8)}. Let P consist of triangulations outside S containing at least two chords of Q. Build the bipartite graph between P and S, joining triangulations exactly when their full chord masks are disjoint. Compute a maximum matching of size m.",
    "progress_signal": "The exact maximum gain over S is |P|-m. If positive, extract a Hall witness X⊆P with |X|>|N(X)|. The explicit family X∪(S∖N(X)) then beats the ear star by exactly |X|-|N(X)|. A matching saturating P rules out every exchange from that pool."
  },
  {
    "idea": "An ear-only counterexample uses the entire cycle of ears, including every obstruction to the paper's compression.",
    "why": "The paper shows that a counterexample must contain, for every i, a triangulation with both ears e_i and e_{i+2}. Also, a selected ear mask cannot have just one or two ears: those ears would hit every member, and the two-ear case is bounded by Theorem 1.10 of the second paper because the two ears coexist in a triangulation.",
    "compute": "For n=10,11,12 enumerate the cyclically nonadjacent ear masks. With C_j the jth Catalan number, the exact weight of mask A is w(A)=Σ_B (-1)^(|B|-|A|) C_{n-|B|-2}, over cyclically nonadjacent supersets B of A. On positive-weight masks of size at least three, solve maximum-weight clique with adjacency A∩B≠∅, requiring every pair {i,i+2} modulo n to occur in some selected mask.",
    "progress_signal": "A certificate is n and the selected masks: verify all pairwise intersections and sum their integer weights. A sum strictly above C_{n-3} gives a counterexample consisting of all triangulations with those exact masks. A certified upper bound of C_{n-3} rules out an ear-only violation at that n."
  },
  {
    "idea": "A decagon counterexample is invariant under reflection through the midpoints of two opposite sides, but uses unrestricted chords for its intersections.",
    "why": "This reflection fixes no ear, so the search cannot simply return an ear star. It also fixes no triangulation: the triangle incident to a fixed boundary side would need a fixed third vertex. Thus the 1,430 triangulations form exactly 715 pairs, small enough to search without truncating their chord sets.",
    "compute": "Use r(i)=9-i. Retain the orbit {T,rT} only if T∩rT≠∅. Join two retained orbits represented by T,U exactly when both T∩U and T∩rU are nonempty; reflection then guarantees the other two intersections. Search this graph for a clique of 215 orbits.",
    "progress_signal": "The 215 representative chord masks are a compact certificate: expanding them gives 430 distinct pairwise-intersecting triangulations, one more than the decagon ear-star size of 429. A certified clique upper bound of 214 excludes this symmetry class only."
  }
]
