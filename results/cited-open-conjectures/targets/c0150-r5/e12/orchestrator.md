{
  "action": "deepen",
  "reason": "Order 27 is the smallest unresolved case. Every tree of this order has a unique centroid, and the rooted branches needed to enumerate it were already used at order 26.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 27-vertex trees have equal stable principal specializations, without restricting their centroid branch profiles.",
    "why": "Deleting the centroid gives an unordered multiset of rooted branches totaling 26 vertices, each of size at most 13. Conversely, every such multiset reconstructs one tree with that unique centroid, so the enumeration is exhaustive and duplicate-free.",
    "compute": "Enumerate all 751,065,460 multisets and compute S_T=L(z∏_U(S_U−F_U)) at q=3 modulo 2^61−1. Bucket by residue, not by branch profile, so all ties are detected with bounded memory. Recover the canonical encodings for every tie and retest at q=2 modulo the same prime. For any surviving pair, compare the exact integer polynomials D_27 S_T, equivalently the stable coefficients through weight 351 inclusive. Report a counterexample only with distinct encodings and exact equality; if all pairs split, report separation through order 27."
  }
}
