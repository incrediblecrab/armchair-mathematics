{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Level 6 is the first level permitting three distinct positive boundary labels, and no reported higher-rank sweep covers it.",
  "hypothesis": {
    "idea": "Test whether the identity survives moving labels 1, 2, and 3 between endpoints, adjacent interior positions, and separated interior positions.",
    "why": "Permuting these labels holds the rank, level, and product modulus fixed while changing which positive frequencies can share a path with each boundary label.",
    "compute": "Test every distinct permutation of (0,1,2,3) at n=3 and (0,0,1,2,3) at n=4, up to reversal, through weights 72 and 80 respectively (four periods each). For an exact transfer, set t=(i+c-1)/2 and let H_c(t) be the maximum path-prefix sum ending at row c, size i. Its predecessors are H_{c-1}(t) and H_{c-1}(t-1): add the cell frequency to the larger existing predecessor, starting row 1 at its frequency. Reject prefixes exceeding 6; include boundary labels in the sums but not the weight. Independently expand the product with integer coefficients, preserving repeated residues. Report the first unequal weight and both counts, or the exact range of agreement."
  }
}
