{
  "action": "team",
  "reason": "Five-point complements are the first unresolved size. A counterexample needs 33 holes, but the empty hole and singletons contribute at most 22. After downward closure, a pair {0,u} must therefore occur as a hole. It must lie in two distinct translates of D: a unique translate would contain the entire family and allow only 32 holes.",
  "hypothesis": {
    "idea": "Split the search by the geometry of the repeated difference u. Test three branches in parallel: 2u=0; D contains {0,u,2u}; or D contains four distinct points {0,u,v,v+u}, after translating D.",
    "why": "The branches are exhaustive: two distinct directed pairs of difference u are reversals, consecutive edges, or disjoint edges. In each branch, every candidate hole lies in a block D+t containing the anchor, so its points belong to D−D.",
    "compute": "For each anchor, enumerate the subsets of its blocks and join two holes when their union fits in any translate of D, not just an anchor block. Search for a 33-clique. To cover unbounded n, classify equality patterns of three-term sums in D, including repetitions and torsion: for y,z in D−D, testing y−z=d_i−d_j uses exactly such an equality. For any hit, retain explicit n, D and 33 holes, and verify a witnessing shift for every pair including self-pairs. Report any unclassified patterns rather than inferring an all-n bound from a cutoff."
  }
}
