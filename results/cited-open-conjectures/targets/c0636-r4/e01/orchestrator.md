{
  "action": "extremes",
  "reason": "An exact half-polynomial scan can find the smallest failing n without guessing where a coefficient changes sign. It also distinguishes fixed low-degree behavior from failures that move with n.",
  "hypothesis": {
    "idea": "Search every degree through the midpoint for n=1 through 32, in increasing order. For larger n, prioritize the transition at k=5n+1, the first degree where the Gaussian denominator cutoff matters.",
    "why": "Reciprocity pairs k with D-k, where D=125n²-25n+4. For k≤5n the coefficient is independent of n: it equals [q^k](1-q)²/∏_{j=1}^k(1-q^j). Thus a negative coefficient specific to a larger n cannot first appear in that stable range.",
    "compute": "Compute g_t=[q^t]∏_{j=1}^{5n}(1-q^{25n+j})/(1-q^j) by exact truncated integer arithmetic. Set a=10n-1, b=15n-1 and compute c_t=g_t-2g_{t-1}+g_{t-2}+c_{t-a}+c_{t-b}-c_{t-a-b}, taking negative indices as zero. Check c_1=-1 and every other c_t≥0 through floor(D/2). Independently certify any violation by expanding the original product modulo q^{t+1} and reporting (n,t,c_t)."
  }
}
