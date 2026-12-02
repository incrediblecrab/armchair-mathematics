{
  "action": "team",
  "reason": "No counterexample is known from these searches. At k=3, n=15, only three profiles remain with h=12, so three parallel tests can settle this entire layer. A counterexample would disprove the higher-k analogue, not the quoted k=2 theorem.",
  "hypothesis": {
    "idea": "Test (x,y,t)=(7,8,3), (6,9,3), and (7,8,4), one per team. These exhaust h=12 up to reversal, and all have z=0.",
    "why": "The two t=3 profiles admit the matching join. In the t=4 profile, every mixed witness attains equality in 2k ≤ |S|+t = 6. Thus all four interface arcs must split into two groups: those leaving L∩X, with distinct heads, and those entering R∩Y, with distinct tails. This restricts mixed cuts without excluding pure ones.",
    "compute": "For t=3, join the two sides' feasible critical-arc masks and retain only joins covering all 12 heavy arcs. For t=4, enumerate pure and equality-compatible mixed cuts, enforce shared-endpoint disjointness, then test all witnesses against one common adjacency matrix. For any survivor, output adjacency rows, degree pairs, all 121 vertex-deletion connectivity checks, and a separating set for each heavy arc. If none survives, report only the h=12 exclusion."
  }
}
