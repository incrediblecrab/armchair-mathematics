{
  "action": "team",
  "reason": "Start with an exact search for the smallest failure, while testing both degree extremes at sizes beyond full partition enumeration.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all degrees at moderate sizes, fixed low degree at large sizes, and fixed distance from the leading degree at large sizes.",
    "why": "RSK gives P_{s,k} as the sum of squared tableau dimensions over shapes with first row k. At degree d, only widths at most d matter. At degree m+n-r, only shapes with at most r boxes below the first row matter. Both edge searches can therefore be exact without computing the full distributions.",
    "compute": "1. Enumerate partitions using the hook-length formula through size 51; scan every coefficient for 1<=m<=n<=50 in increasing n, using P_0=1 for the empty permutation. 2. Use Gessel's bounded-LIS determinant and successive width differences to scan degrees d<=10 through n=300. 3. Enumerate shapes (s-j,mu) with mu a partition of j<=10 and mu_1<=s-j to scan degrees m+n-r for r<=10 through n=300. For any negative coefficient, record (m,n,d) and both exact product coefficients separately."
  }
}
