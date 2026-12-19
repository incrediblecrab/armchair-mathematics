{
  "action": "team",
  "reason": "Two spanning-tree cases remain at (x,y)=(5,7). They can be tested independently of the tightest balanced case, (6,6,ℓ,h)=(6,6,3,9), where every high degree is exactly four.",
  "hypothesis": {
    "idea": "Test whether one completion can supply cuts for every heavy arc in each of (x,y,ℓ,h)=(5,7,3,11), (5,7,4,11), and (6,6,3,9), with k=3 and n=12.",
    "why": "In the first case exactly one Y tail has outdegree five; the rest have four. In the second, F consists of a three-edge matching plus one edge, so there are only four light-block shapes up to bipartition-preserving isomorphism. In the third, H has three components and reversal exchanges the two sides.",
    "compute": "Assign one case per team. Enumerate H and require a shared P,Q satisfying the degrees and diagonal-matching constraints. For each heavy edge e require some I,J with H[I,J]={e} and |I|+|J|+|U|+|W|−ν(F[U,W])≥10, where U is the set of X rows avoiding J in P, W the Y columns avoiding I in Q, and ν the maximum matching size. It equals the minimum number of conflicting endpoints that must be omitted. For any survivor, contract a diagonal matching, output the arc list and degree pairs, check strong connectivity after all 79 deletions of at most two vertices, and give a separating set for each arc after its removal. Report exclusions separately for fully enumerated cases."
  }
}
