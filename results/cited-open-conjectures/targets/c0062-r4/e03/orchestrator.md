{
  "action": "extremes",
  "reason": "The 19 settled pairs need no further testing. For larger dominance gaps, a negative leading term along a rational slope would pinpoint where to look for an exact counterexample without guessing how large k must be.",
  "hypothesis": {
    "idea": "Test whether an interior coefficient becomes negative as k grows for targets of width at least three. Start with (6,4,2) → (3,3,3,3) and (6,4,3,1) → (3,3,3,3,2), whose maximum prefix gaps are both four.",
    "why": "Between consecutive q-exponents of F, setting d=xk fixes the active binomial summands for sufficiently large k. After cancellation, the highest nonzero coefficient in k is a polynomial in x. A negative value at a rational slope forces negative integer coefficients along that slope for all sufficiently large multiples of its denominator.",
    "compute": "Compute F exactly for each pair. On every open slope interval, use exact real-root isolation to find where the leading polynomial is negative. For a rational witness x=p/r, substitute (k,d)=(rm,pm) and double m until the exact binomial sum is negative. Also test d=Ak+s at each breakpoint A for every integer offset s from min(b)-1 through max(b)+1 in that q-slice; these offsets can expose cancellations the open-interval test misses. Verify any negative value by independently expanding the specialized normalized J in the Hall–Littlewood P basis."
  }
}
