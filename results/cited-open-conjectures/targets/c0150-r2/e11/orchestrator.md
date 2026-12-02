{
  "action": "deepen",
  "reason": "Order 29 is the smallest size not excluded by the reported searches. Every tree of this order has a unique centroid, so one enumeration covers all 5,469,566,585 isomorphism classes.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 29-vertex trees have the same stable principal specialization.",
    "why": "Deleting the centroid gives an unordered multiset of rooted limbs totaling 28 vertices, each of order at most 14. Conversely, every such multiset determines exactly one tree, so this search misses no pair.",
    "compute": "Enumerate the limb multisets with recoverable 64-bit IDs and check the class count. Verify that D_29 is nonzero at q=3 and q=9 modulo 998244353, then group all trees by the joint residue (S_T(3), S_T(9)). For each tied pair, compare exact coefficients from weight 0 upward. One mismatch rules it out; agreement through weight 406 inclusive certifies equality because deg(D_29 S_T) ≤ 406. For any equality, return both canonical tree encodings and their common exact numerator D_29 S_T."
  }
}
