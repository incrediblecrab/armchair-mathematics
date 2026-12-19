{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but order 23 is the first order not settled by exhaustive comparison. Its odd size gives every tree a unique centroid, making a complete search feasible without restricting the branching profile.",
  "hypothesis": {
    "idea": "No two nonisomorphic 23-vertex trees have the same stable principal specialization.",
    "why": "Deleting the centroid gives a canonical multiset of rooted branches of total size 22, each of size at most 11. In decreasing size order, the shortest prefix of total size at least 8 has size at most 14: either the first branch suffices, or every branch has size at most 7. Thus both halves have size at most 14, and their forest products can be reused across trees.",
    "compute": "Enumerate the canonical multisets and require exactly 14,828,074. For each half H cache P_H=∏_{B∈H}(ℒ(F_B)−F_B). For halves A,B evaluate S_T=ℒ(zP_A P_B) by a dot product using cached ℒ(z^{i+1}P_B). Group first at q=3 modulo 998244353; compare every tied pair at q=7 modulo 167772161. Report the first-pass tie count and the product of squared second-pass differences modulo the second prime. For any surviving pair, compare all coefficients of D₂₃S_T through its degree bound 253 over the integers. Claim a counterexample only with both edge lists, distinct canonical centroid encodings, and the common exact numerator."
  }
}
