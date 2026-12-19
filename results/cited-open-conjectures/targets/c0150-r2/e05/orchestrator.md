{
  "action": "deepen",
  "reason": "Order 23 is the smallest unexcluded order. Every tree at this order has a unique centroid, so one enumeration covers all 14,828,074 unlabeled trees.",
  "hypothesis": {
    "idea": "Two distinct centroid limb multisets of total order 22 yield the same stable principal specialization.",
    "why": "Removing the centroid gives an unordered multiset of rooted limbs, each of order at most 11. This multiset determines the tree up to isomorphism, so a collision between distinct multisets would be a counterexample.",
    "compute": "Enumerate the canonical multisets and check the total against 14,828,074. Verify D_23(3) and D_23(9) are nonzero modulo 998244353, then bucket trees by S_T(3) and split tied buckets by S_T(9). For each surviving pair, compute the exact integer coefficients of S_T through weight 253 inclusive. Agreement certifies equality because D_23(0)=1 and deg(D_23 S_T)≤253. Report any counterexample with both edge lists and the common exact numerator D_23 S_T; otherwise report the number of pairs excluded at each stage."
  }
}
