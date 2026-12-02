{
  "action": "deepen",
  "reason": "Deficit 128 is a natural cutoff: for every r≤128, the proved region covers m≥2r, and every remaining ray has m≤255. The existing sweep covers n≤256, so one exact polynomial calculation per remaining ray can settle all n, not just extend the search window.",
  "hypothesis": {
    "idea": "For 1≤r≤128 and 2≤m<2r, the polynomial H(t)=[z^r](Q_{m−1}Q_{257+t}−Q_mQ_{256+t}) has nonnegative coefficients in the binomial basis binom(t,j).",
    "why": "The analogous certificates succeeded through r=12. At n=256+t both long rows are stable through degree r, so H has degree at most 2r−1. Nonnegative forward differences at t=0 would certify H(t)≥0 for every integer t≥0.",
    "compute": "Start at r=128 and work downward. Use the actual short rows Q_{m−1},Q_m and the stable formula for long rows through 512 to compute H(0),…,H(2r−1) exactly. Test all forward differences Δ^jH(0). A negative higher difference is not a counterexample: shift the origin, checking each skipped H(t), until the tail is certified. If H(t)<0, independently recompute both product coefficients at n=256+t and d=m+n−r from the hook-length formula."
  }
}
