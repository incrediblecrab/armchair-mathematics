{
  "action": "extremes",
  "reason": "Reciprocity pairs degrees k and D−k, where D=125n²−25n+4. An exact scan through the midpoint therefore tests every coefficient for each n, including the center.",
  "hypothesis": {
    "idea": "Test small n exhaustively before pursuing a particular degree regime.",
    "why": "The first numerator factor from the Gaussian polynomial is 1−q^(25n+1). A low-degree scan stopping before it would miss any sign change caused by numerator cancellation.",
    "compute": "For n=1 through 32, truncate at floor(D/2). Start with (1−q)²; for each j in the list 1,…,5n,10n−1,15n−1, divide by 1−q^j via ascending updates a[t]+=a[t−j]. For j=25n+1,…,30n, multiply by 1−q^j via descending updates a[t]−=a[t−j]. Use exact integers. Report the first (n,t,a[t]) violating the claimed sign or the value at t=1; otherwise report the verified range."
  }
}
