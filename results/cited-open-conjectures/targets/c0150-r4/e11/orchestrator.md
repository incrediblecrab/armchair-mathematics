{
  "action": "deepen",
  "reason": "Order 27 is the first unresolved order. Every 27-vertex tree has a unique centroid, so one exhaustive search can find a minimum-order counterexample or extend the verified range through 27.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 27-vertex trees have identical stable principal specializations.",
    "why": "Deleting the centroid gives an unordered multiset of rooted branches, each of size at most 13, totaling 26 vertices. Conversely, every such multiset gives one tree with that centroid. Thus distinct canonical multisets certify nonisomorphism.",
    "compute": "Enumerate the branch multisets and check the count is 751,065,460. Use the rooted recurrence to evaluate P_T(3) modulo 2^61−1 after checking D_27(3) is nonzero modulo that prime. Bucket by residue prefix and sort within buckets so ties across branch profiles are retained. Reevaluate every tied pair at a second valid point. For any survivor, output both canonical trees and all coefficients of D_27(P_T−P_T′) through degree 351; an all-zero vector is an exact certificate because 351 is the degree bound."
  }
}
