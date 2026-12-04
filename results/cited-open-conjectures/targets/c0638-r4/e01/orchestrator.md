{
  "action": "extremes",
  "reason": "Start with an exact scan of all interior k. The smallest relative margin matters more than the smallest raw difference: it identifies where the inequality comes closest to reversing as n grows.",
  "hypothesis": {
    "idea": "The weakest relative margin may occur in the right tail, near k = (2 − √2)n rather than near the typical LIS length.",
    "why": "The expected number of increasing k-subsequences is M_k = binom(n,k)/k!. Its adjacent ratio is M_k²/(M_{k−1}M_{k+1}) = (1+1/k)²(1+1/(n−k)), whose leading excess over 1 is minimized near (2 − √2)n. This is a search heuristic, not a certificate: M_k counts subsequences, not permutations with LIS exactly k.",
    "compute": "For n through 60, compute P_{n,k} exactly by summing (n!/∏h(c))² over partitions of n with first row k, using RSK and the hook-length formula. Check each row sums to n!, and locate its minimum interior adjacent ratio by integer cross-multiplication. If a ratio is below 1, return n, k, the three exact counts, and their negative difference P_{n,k}²−P_{n,k−1}P_{n,k+1}. Otherwise use the observed minimizers, not the proxy alone, to target larger n."
  }
}
