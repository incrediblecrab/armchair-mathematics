{
  "action": "deepen",
  "reason": "Rank four has not been tested for multiple periods. The boundaries (2,2,1,1,1) and (2,1,2,1,1) keep k=7 and M=22 fixed but move one unit of boundary load toward the middle of a seven-row path. Test both through weight 66.",
  "hypothesis": {
    "idea": "A mixed rank-four boundary could produce a wrong first-period exponent or a later failure of periodicity that the earlier rank-four tests through weight 24 could not detect.",
    "why": "A diagonal transfer makes the test exact without enumerating partitions individually: the maximum load of a path ending at a cell is its frequency plus the larger of its two predecessor loads. Every such path prefix extends to the last row, so a load above 7 can be rejected immediately.",
    "compute": "Sweep diagonals t≥0 with cell index i=2t+1−c in row c. Compute H[t,c]=f_i^(c)+max(H[t,c−1],H[t−1,c−1]), taking absent predecessor loads as zero and skipping absent cells. Fix the prescribed boundary frequencies at weight zero. At positive cells sum over frequencies with H≤7, weighting by q^(i f_i^(c)); merge equal frontiers and truncate above degree 66. Recover Euler exponents from each exact series. Compare all 66 coefficients with the displayed product and compare e_r with e_(r+22) for 1≤r≤44. If either test fails, independently recompute the first discrepancy by splitting paths at row four; report a refutation of Primc’s weaker claim only for a verified period failure."
  }
}
