{
  "action": "deepen",
  "reason": "The evidence favors positivity, but widths 11 and 12 are exhausted only for bare shapes, not for ribbon attachments. A single core whose tip density is negative on an interval would produce counterexamples at arbitrarily large widths.",
  "hypothesis": {
    "idea": "Test whether any connected core of exact width 11, then 12, has a top-right tip density H_C that is negative somewhere in (0,1).",
    "why": "The strict-chain counts give the density directly: H_C(x)=Σ_{k,s} (−1)^(k−1) c_{k,s} binom(k−1,s−1) x^(k−s)(1−x)^(s−1). This follows by simplifying the two binomial factors in the pinned filling count before applying the Newton transform, avoiding interpolation.",
    "compute": "Elevate each density to Bernstein degree |C|−1. Discard cores with all coefficients nonnegative; for mixed signs, use exact real-root isolation to test the polynomial itself. If H_C(p)<0 at a rational p=a/b, take e=ma and h=m(b−a), doubling m until the exact beta moment is negative; concentration at p guarantees termination. Report the resulting strict partitions λ,μ and independently certify the negative slope from their full strict-chain vector."
  }
}
