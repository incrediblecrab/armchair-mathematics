{
  "action": "team",
  "reason": "There is an exact cancellation worth targeting: with s=a+b and p=ab, the leading 3-by-3 Hankel minor has x² coefficient 2s⁴+4s²p−p². This is nonnegative in a,b, so it is not a counterexample, but it identifies a negative term whose effect can be measured at higher orders.",
  "hypothesis": {
    "idea": "In an untested minor, negative terms in the s,p basis may survive conversion back to a,b. Test this alongside the all-gap certificate rather than relying on either search alone.",
    "why": "If a fixed shape-degree layer is Σ_l g_l s^(d−2l)p^l, its exact coefficient at a^(d−j)b^j is Σ_l g_l binom(d−2l,j−l). This distinguishes genuine failures from negative basis coefficients and makes every split testable.",
    "compute": "Parallelize three tests: (1) extend the all-gap certificate to the first open degrees d=11,13,16,20,25 for r=3,…,7; (2) use paired factors from (8.1) and the binomial sum to scan interior layers for column partitions of weight >12 with at least three distinct positive parts; (3) screen higher-order lowest-x layers by computing F(1,b) modulo b^m−1 for several small m. A negative residue sum guarantees a negative coefficient in that class. For any hit, isolate the exponent and recompute its signed integer coefficient directly from (8.1) with explicit I,J."
  }
}
