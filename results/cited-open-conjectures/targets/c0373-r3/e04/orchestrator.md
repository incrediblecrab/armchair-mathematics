{
  "action": "deepen",
  "reason": "The exact certificates favor the conjecture. A different test from extending the row cutoff is to examine the LIS fluctuation window: even at n=256, adjacent coefficients are about 0.40 apart on its limiting scale, so a narrow sign change in a higher iterate could remain unresolved.",
  "hypothesis": {
    "idea": "A higher iterate could first become negative near k = 2√n + s n^(1/6), where the limiting coefficient profile is the Tracy–Widom GUE density f = F₂′.",
    "why": "For lattice spacing h, [g(s)² − g(s−h)g(s+h)]/h² tends to T(g) = (g′)² − gg″. Thus a negative T-iterate gives a specific location and depth to test, unlike a ratio that merely misses the sufficient certification bound.",
    "compute": "Use high-precision Taylor coefficients from Painlevé II to scan −10 ≤ s ≤ 12 through depth 16, starting with g = F₂′, not F₂. Refine any negative interval and repeat at higher precision. If one persists at depth r, search n ≥ 257 with scaled k in that interval. Compute the exact P coefficients from k−r through k+r and apply L exactly r times; report a counterexample only with explicit n, k, r and the negative integer."
  }
}
