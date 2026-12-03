{
  "action": "team",
  "reason": "Start with an exhaustive exact search, then extend it in both coefficient tails. The leading coefficient cancels for every pair, so testing polynomial values would miss one of the tightest regimes.",
  "hypothesis": {
    "idea": "Test three possible locations for a negative coefficient: the interior at moderate sizes, a fixed distance below the leading degree at large sizes, and a fixed low degree at large sizes.",
    "why": "The two tails admit exact computations that do not require enumerating all partitions of the larger index. This lets them probe beyond the exhaustive search, including both adjacent and widely separated index pairs.",
    "compute": "1. Use RSK and the hook-length formula to compute P_{s,k}=sum_{lambda partition of s, lambda_1=k}(f^lambda)^2 through s=51. Check every coefficient for 1<=m<=n<=50, with P_0=1. 2. For degree m+n-d with d<=10, enumerate only shapes with at most d boxes below the first row; extend the search to n=500. 3. For degrees r<=10, compute bounded-LIS counts by the exact truncated Gessel determinant, difference consecutive bounds to obtain exact-length counts, and scan through n=200. For any negative coefficient, report (m,n,r) and both integer convolution sums so the sign can be independently verified."
  }
}
