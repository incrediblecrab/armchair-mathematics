{
  "action": "team",
  "reason": "Run three exact searches in parallel: finite B3/B4 for unequal root lengths, finite D4 for branching, and affine A2/C2/G2 in increasing top length. The affine searches can exhaust each interval without imposing a cutoff on reflection length.",
  "hypothesis": {
    "idea": "A counterexample may occur where q_w(x)=0 and every positive-defect upward neighbor of x fails the maximal-representative condition, although some z in [x,w] has positive defect.",
    "why": "For each pair x,w it suffices to test J=D_R(x)∩D_R(w), where D_R denotes right descents. This J is spherical, keeps both endpoints maximal, and contains every other eligible J. Enlarging J only removes eligible neighbors; it changes neither the interval nor the defects. Thus this reduction cannot miss a counterexample.",
    "compute": "Build [e,w] by reduced subwords. At each upper vertex v enumerate its left inversions and record each downward reflection edge once, counting it at both endpoints. For any hit, return reduced words for x,w,z, the set J, the exact degrees at x and z, and the complete list of upward neighbors of x in M_J∩[e,w] with their degrees."
  }
}
