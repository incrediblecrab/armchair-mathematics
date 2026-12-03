{
  "action": "deepen",
  "reason": "Rank 52 is the first gap in the certificate, not evidence of failure. The direct edges that weaken the protected-leaf bound also constrain how many vertices a diameter path can visit. Test both effects in the same spanning tree.",
  "hypothesis": {
    "idea": "The rank-52 survivors disappear when the single-star correction is replaced by a correction for every connected component of the direct-edge graph.",
    "why": "In each direct component C choose a spanning tree of diameter q_C, then extend their union to the protected-leaf spanning tree. Any diameter path intersects each chosen tree in at most one path, so it misses at least |C|−1−q_C vertices there. These misses are disjoint from the protected corridor and tail leaves. Thus n+2−2r ≥ k−e+f+t+Σ_C(|C|−1−q_C), with at most two protected leaves on the path.",
    "compute": "Screen rank-52 direct graphs before assigning corridor lengths. Use f ≥ Σ_v a_v/(a_v+1), where a_v is direct degree, then use minimum-diameter spanning trees for surviving direct components. Test leafless Δ=8,9,10 and budget marked cores separately without that Δ restriction. Expand only survivors; check every eccentricity by BFS and certify the sign of 1+R−r from exact endpoint-degree edge counts."
  }
}
