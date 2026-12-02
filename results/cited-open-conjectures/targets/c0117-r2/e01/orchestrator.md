{
  "action": "team",
  "reason": "Start with an exact scan of all index pairs, then extend it in two directions where individual coefficients can be computed without enumerating every partition.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all degrees at modest sizes, fixed low degrees at large sizes, and fixed distance below the top degree at large sizes.",
    "why": "The leading terms cancel for every pair, so the upper edge deserves a separate test. At both edges, restricting the LIS length makes a larger exact search feasible. The full scan guards against overlooking an interior or off-diagonal failure.",
    "compute": "1. For r=1 through 41, use RSK and the hook-length formula to compute P[r,k] as the sum of (r!/product of hook lengths)^2 over partitions of r with first row k. Check row sums against r!, then scan every coefficient for 1<=m<=n<=40, taking P[0,0]=1 for the empty permutation. 2. Extend the low-degree scan using bounded-LIS counts from Gessel's determinant; difference adjacent bounds to recover exact-length counts. 3. For degree d=m+n-t with 0<=t<=8, extend to larger pairs by enumerating shapes (r-j,mu) with j<=t and mu a partition of j that fits below the first row. For any negative coefficient, report (m,n,d) and both exact convolution sums, and independently recompute the entries involved."
  }
}
