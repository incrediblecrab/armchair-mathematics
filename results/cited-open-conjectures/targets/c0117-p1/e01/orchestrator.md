{
  "action": "team",
  "reason": "A diagonal check tests only ordinary q-log-convexity. An exact search over all index gaps, paired with two cheaper searches at the degree extremes, covers more of the conjecture.",
  "hypothesis": {
    "idea": "A negative coefficient may occur for unequal indices or near a degree boundary at sizes beyond a full-row search.",
    "why": "RSK gives P_{s,k} as the sum of squared hook-length tableau counts over partitions of s with first row k. Low degrees require only bounded-width shapes; high degrees require only shapes with few cells below the first row.",
    "compute": "Run three exact searches for D=P_{m-1}P_{n+1}-P_mP_n, with P_0=1: (1) every coefficient for 1<=m<=n<=40; (2) degrees 2 through 6 for n<=120, using only first rows of length at most 5; (3) degrees m+n-d for 0<=d<=12 and n<=300, enumerating tails of size at most 12. For any negative coefficient, report (m,n,degree) and both integer convolution sums. Treat a clean search only as bounded evidence."
  }
}
