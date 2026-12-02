{
  "action": "deepen",
  "reason": "The deepest test covers only three rows. An exact transfer can test asymmetric boundaries in higher ranks without enumerating partitions individually.",
  "hypothesis": {
    "idea": "Search for a discrepancy when paths can collect frequencies near several unequal boundary labels. Test every boundary composition at ranks n=3,4,5 and levels k=2,3, up to row reversal, through weight N=4(2k+2n).",
    "why": "This covers adjacent and separated nonzero labels without assuming which arrangement matters. Four product periods also test beyond the first exclusions, where the existing comparisons found cancellation.",
    "compute": "Let H(c,i) be the maximum sum of a path ending at cell (c,i). Sweep by size, storing H on two adjacent columns; their entries interlace into one weakly increasing sequence in row order, bounded by k. On adjoining column i+1, recover each frequency in column i as H(c,i)−max(H(c−1,i−1),H(c−1,i+1)), with missing predecessors valued at zero. Enforce the prescribed frequencies at −1 and 0 without weighting them. Weight positive columns by q to the power i times their frequency sum, truncate at N, and force frequencies above N to zero through N+2n so the height profile clears. Compare every coefficient with an independent expansion of the stated product. If a mismatch appears, recompute its least weight by direct path enumeration and report the boundary, weight, and both exact counts."
  }
}
