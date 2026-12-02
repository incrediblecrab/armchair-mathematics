{
  "action": "deepen",
  "reason": "A finite calculation can settle the remaining upper-tail range for every size, rather than merely extending the scan past 128.",
  "hypothesis": {
    "idea": "For each deficit 2 ≤ t ≤ 16, the stable-tail difference has nonnegative bivariate Newton coefficients in u = m−(2t+1) and v = n−m.",
    "why": "In this range, b_r(s) = P_{s,s−r} is a hook-length polynomial of degree at most 2r for every r ≤ t. The leading terms cancel in the product difference, giving total degree at most 2t−1. Nonnegative Newton coefficients therefore certify the entire quadrant u,v ≥ 0.",
    "compute": "For each t, evaluate F(u,v) = Σ_{r=0}^t [b_r(m−1)b_{t−r}(n+1) − b_r(m)b_{t−r}(n)] exactly on u,v ≥ 0 with u+v ≤ 2t−1. Compute every mixed forward difference Δ_u^i Δ_v^j F(0,0) for i+j ≤ 2t−1. If all are nonnegative, combine the certificate with the existing m ≤ 2t result. If one is negative, use it only to guide evaluation: report a counterexample only for an explicit negative F(u,v), at degree m+n−t."
  }
}
