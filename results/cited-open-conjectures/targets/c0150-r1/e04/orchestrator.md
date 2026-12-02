{
  "action": "team",
  "reason": "Settle order 20 with a duplicate-free enumeration. In parallel, a ratio test makes billions of central-edge switches searchable, and an eight-arm construction removes the three-omission distinction that defeated the four-arm search.",
  "hypothesis": {
    "idea": "Test three places a collision could survive: the first unchecked order, mixed-size central-edge switches, and routing pairs that agree on every projection to three routing positions.",
    "why": "For a central-edge switch, the equal-hub-color subtraction is common to both trees. Thus the full specializations tie exactly when K_AC K_BD = K_AD K_BC. For fixed A,B this is a repeated projective ratio, so there is no need to enumerate all pairs C,D. For routing, the eight even-parity four-bit rows and the eight odd-parity rows have identical projections onto any three columns. Omitting at most three matching edges therefore cannot distinguish the two arm inventories.",
    "compute": "1. Generate order 20 directly: single-centroid branch multisets have total size 19 and maximum size 9; bicentroid trees are unordered pairs of rooted size-10 halves. Require exactly 823065 trees, sieve at q=3, and reevaluate only ties. 2. For each distinct rooted A,B of sizes at most 7, hash [K_AC:K_BC] over rooted C of sizes at most 11. Retain repeated ratios and handle (0,0) separately by the cross-product test. 3. In the matched-spider construction, place the four parity columns at every four depths among d=4 through 7, filling other depths with common constant columns. Compare full values, not just omission strata. In every search, certify a survivor only with distinct unrooted canonical codes and identical integer numerators D_n S_T."
  }
}
