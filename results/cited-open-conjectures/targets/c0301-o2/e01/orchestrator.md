{
  "action": "team",
  "reason": "Start with three exact searches: mixed boundary labels at small rank, sparse labels at higher rank, and distinct boundaries for which the displayed product is identical. The third test can detect a failure by comparing two admissible-partition counts directly.",
  "hypothesis": {
    "idea": "Test whether the positions of nonzero boundary labels affect admissibility in a way the theta product misses.",
    "why": "Small rank permits a deeper coefficient search; higher rank permits several separated interior labels. If two boundaries have the same product but different counts at even one weight, at least one is a counterexample.",
    "compute": "In parallel: (1) test every boundary for 2≤n≤4 and 1≤k≤4 through weight 16; (2) test 5≤n≤8 and 2≤k≤4 with two or three nonzero labels through weight 8; (3) for fixed (n,k), group boundaries by the exact multiset of theta exponents a and M−a, retaining multiplicities, where M=2n+2k. Compare counts within groups after excluding pairs related by row reversal. Count the left side by enumerating legal coloured frequency vectors and computing the maximum path sum row by row, including the boundary. At weight d it suffices to retain columns −1 through d+2n−2: every violating path touches a positive entry and has only 2n−2 steps. For the first discrepancy, record the boundary, degree, and both integer coefficients for independent verification."
  }
}
