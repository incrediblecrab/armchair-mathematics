{
  "action": "deepen",
  "reason": "The reported census through 28 vertices supports the conjecture but does not prove it. Order 29 is the first unresolved case, and its unique centroid makes an exhaustive search possible without duplicate trees.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 29-vertex trees have identical stable principal specializations.",
    "why": "Removing the centroid gives an unordered multiset of rooted branches, each of size at most 14, totaling 28 vertices. Distinct canonical multisets represent nonisomorphic trees, so a certified collision would be a counterexample of minimum order.",
    "compute": "Enumerate all 5,469,566,585 canonical multisets. Check that D_29 is nonzero at q=3 and q=9 modulo 2^61−1. Use the rooted recurrence to evaluate at q=3, group equal residues across all branch profiles, and reevaluate every tie at q=9. For each surviving pair, compute D_29(P_T−P_T′) exactly over the integers. Its degree is at most 406; report a counterexample only if every coefficient vanishes, and supply both canonical tree codes with the certificate."
  }
}
