{
  "action": "deepen",
  "reason": "Order 23 is the first order not covered by the exhaustive results. Its unique centroid makes a complete search feasible, and a collision there would be a counterexample of minimum order.",
  "hypothesis": {
    "idea": "Two distinct order-23 centroid branch multisets may give the same stable principal specialization.",
    "why": "Every order-23 tree has a unique centroid. Removing it gives an unordered multiset of rooted branches, each of size at most 11, totaling 22 vertices. Distinct canonical multisets therefore certify nonisomorphism without a separate pairwise test.",
    "compute": "Enumerate the multisets and check the count is 14,828,074. Use the rooted recurrence to evaluate P_T at q=3 modulo 998244353, retaining a recoverable multiset ID for each tree. Compare every pair tied at 3 again at 9 after checking denominator invertibility. For any pair tied twice, output both edge lists and compute D_23(P_T−P_T′) exactly over the integers; only the zero polynomial certifies a counterexample. If all first-point ties separate at 9, report their count and the nonzero product of their squared differences modulo the prime."
  }
}
