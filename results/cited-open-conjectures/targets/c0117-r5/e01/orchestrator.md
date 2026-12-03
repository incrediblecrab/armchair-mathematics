{
  "action": "team",
  "reason": "Start with an exhaustive exact search, then extend it independently at both degree extremes. The leading coefficient cancels for every pair, and the lowest coefficient cancels for m ≥ 2, so the neighboring coefficients deserve particular attention.",
  "hypothesis": {
    "idea": "Test three possible failure regimes: an interior coefficient at moderate sizes, a fixed small degree at large sizes, or a fixed small deficit from the leading degree at large sizes.",
    "why": "The two tail searches can reach beyond the exhaustive search without approximations: a low-degree coefficient needs only bounded first-row lengths, while a near-leading coefficient needs only shapes with a bounded number of boxes below the first row.",
    "compute": "Use RSK and the hook-length formula: P_{t,k} is the sum of (t!/∏h(c))² over partitions of t with first row k. First check every coefficient for 1 ≤ m ≤ n ≤ 50, using P_0=1. Independently extend the search for degrees d ≤ 6 and for deficits m+n−d ≤ 6, testing both m=n and separated pairs. For any negative coefficient, report (m,n,d) and both exact convolution sums, not just their difference."
  }
}
