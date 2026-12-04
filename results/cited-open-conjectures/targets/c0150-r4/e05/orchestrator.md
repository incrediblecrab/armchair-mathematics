{
  "action": "deepen",
  "reason": "Order 21 is the smallest unresolved order. The family searches skipped most trees at that order; a complete census can either produce a counterexample of minimum order or rule out all 2,144,505 trees at once.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 21-vertex trees have identical stable principal specializations.",
    "why": "Every 21-vertex tree has a unique centroid. Removing it gives an unordered multiset of rooted branches, each of size at most 10, totaling 20 vertices. Conversely, every such multiset gives one tree with that centroid, so distinct canonical multisets certify nonisomorphism.",
    "compute": "Enumerate the canonical multisets and check the count is 2,144,505. Precompute each rooted branch factor P_U−F_U(z) and evaluate L(z∏_U(P_U−F_U(z))) at q=3 modulo 998244353. Retain every code in a tied bucket and refine those buckets at q=9. For each surviving pair, compute the integer polynomial D_21(P_T−P_T′), where D_21=∏_{j=1}^{21}(1−q^j). Its degree is at most 210. Report a counterexample only with both canonical tree codes and their identical exact cleared numerator. If the residue pairs alone are all distinct, they certify exclusion at order 21."
  }
}
