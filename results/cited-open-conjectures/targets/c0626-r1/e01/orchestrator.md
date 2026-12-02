{
  "action": "swarm",
  "reason": "Test three regimes in parallel: binary linear codes for exponent 2, exact multiplicity searches for small nonbinary groups, and structured sequence families for higher-rank p-groups. Start where D(G) is known exactly and k = ceil(D(G)/n), the first index at which one failure refutes the conjecture.",
  "hypothesis": {
    "idea": "For G = C_2^r, seek a binary matrix with r rows and L = 2k+r columns whose kernel has no vector of weight 2k.",
    "why": "D(C_2^r) = r+1, so L is exactly the conjectured threshold. A kernel vector of weight 2k is precisely an indexed zero-sum subsequence of that length, even when columns repeat.",
    "compute": "For small r, test both r = 2k-1 and r = 2k-2. For any candidate, return the columns and compute the exact count by subset DP indexed by cardinality and group sum. A zero entry at (2k,0) certifies s_{2k}(G) > L. Use the same certificate at (kn,0) for nonbinary candidates."
  }
}
