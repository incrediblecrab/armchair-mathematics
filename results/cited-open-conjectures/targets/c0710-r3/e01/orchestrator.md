{
  "action": "extremes",
  "reason": "It suffices to test the last length before each new square enters the benchmark. This removes the need to scan every N and gives an exact target for a competing progression.",
  "hypothesis": {
    "idea": "A competing residue class may contain a short block of consecutive square hits, even if its long-run density is lower. Search over starting points, not just progressions starting at 1.",
    "why": "Let r_k be the kth positive integer coprime to 6. The benchmark first reaches k squares at B_k = 1 + (r_k² − 1)/24. Thus a counterexample exists exactly when some k ≥ 5 square hits fit in B_k − 1 terms: at that length the benchmark has exactly k − 1.",
    "compute": "Start with 1 ≤ q ≤ 1000 and 5 ≤ k ≤ 256. Group roots x = 0,…,q−1 by x² mod q, then extend each sorted list periodically by adding q. For each first-period root x and its (k−1)th successor y, test 1 + (y²−x²)/q < B_k. First-period starts suffice: subtracting q from every root of a later block preserves the residue and shortens the span. For any hit, set N = B_k−1 and a = x²; report the exact square terms in that progression and the benchmark count."
  }
}
