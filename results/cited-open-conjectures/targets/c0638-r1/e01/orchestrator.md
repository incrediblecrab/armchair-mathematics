{
  "action": "deepen",
  "reason": "An exact scan can test every LIS length without guessing which regime is vulnerable. If no inequality fails, the smallest relative gaps will identify where to look next.",
  "hypothesis": {
    "idea": "Test whether any interior pair (n,k) with n ≤ 150 violates the inequality, and locate the closest pair to equality in each row.",
    "why": "Gessel’s generating function gives D_k(x) = Σ_n A(n,k)x^n/(n!)², where A(n,k) counts permutations with LIS at most k. Thus adjacent differences recover the exact-length counts in the conjecture, not a smoothed approximation.",
    "compute": "Start with D_0=1 and D_1=Σ_{j=0}^{300} x^j/(j!)². Use the Toda recurrence D_{k+1}=[D_k(D_k′+xD_k″)−x(D_k′)²]/D_{k−1} in exact truncated series, dropping one degree of precision per step. Recover P_{n,k}=(n!)²[x^n](D_k−D_{k−1}) and compare the integer products. Independently verify any negative gap by summing (n!/∏hook lengths)² over partitions of n with first row k−1, k, and k+1 separately. If none is negative, rank interior k by the exact ratio (P_{n,k}²−P_{n,k−1}P_{n,k+1})/P_{n,k}²."
  }
}
