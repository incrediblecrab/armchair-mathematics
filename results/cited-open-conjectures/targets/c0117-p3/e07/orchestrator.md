{
  "action": "team",
  "reason": "The evidence favors the conjecture. Three independent tests can close every remaining case through n=300, check a whole new degree without an upper cutoff, and probe the near-diagonal regime where the observed ratios are closest to 1.",
  "hypothesis": {
    "idea": "Test whether positivity persists (1) in the omitted small cases, (2) at degree d=13 for all m,n, and (3) when the top deficit r grows with n rather than staying fixed.",
    "why": "The first test removes a gap in the exact record. The second needs just one new column certificate, k=12. The third can reach much larger n without building full rows, since only the top r+1 entries enter the coefficient.",
    "compute": "1. Use hook-length rows for every remaining pair at 14≤n≤17 and every diagonal at 18≤n≤44; check all degrees. 2. Apply the moment-ratio certificate to k=12, check the earlier column determinants, then use the fixed-m tail bound and exact residual convolutions for d=13. 3. For t≥2a, derive and validate against hooks the shortcut Q_a(t)=Σ_{b=0}^a (! (a−b))/(a−b)! · b! · ([z^b](1+z)^t exp(−z))², where !j is the derangement number. Use it for exact full convolutions at 15≤r≤128, gaps n−m=0,1,2, and m=max(301,2r+1), r², r³ whenever m−1≥2r. Report a counterexample only with its integer triple and both exact product coefficients."
  }
}
