{
  "action": "deepen",
  "reason": "Order 21 is the smallest unresolved case. Centroid enumeration can cover it without generating duplicates or excluding comparisons across branching classes. The same method extends to order 22 with one extra case.",
  "hypothesis": {
    "idea": "Test whether any two distinct centroid records at order 21, then 22, have identical stable principal specializations.",
    "why": "Every order-21 tree has a unique centroid. Removing it gives an unordered multiset of rooted branches, each of size at most 10, totaling 20 vertices. Conversely, every such multiset gives one tree, and distinct multisets certify nonisomorphism.",
    "compute": "Cache F_U and H_U=S_U−F_U for each rooted branch type. Enumerate multisets in canonical order, reusing partial products, and evaluate L(z∏H_U) at q=3 modulo 998244353. Check that the order-21 table contains exactly 2,144,505 records. At order 22, enumerate unique-centroid records with branch sizes at most 10 totaling 21; add unordered pairs of rooted size-11 halves joined by an edge, scored by S_A S_B−L(F_A F_B). Pool both cases before testing ties and check for 5,623,756 records. Recheck first-residue ties at q=9; for every surviving pair, compare the exact integer polynomials D_n S_T and report both centroid records and the common polynomial if equal."
  }
}
