{
  "action": "deepen",
  "reason": "At (g,p)=(21,7), exponent 7 is already attained. A DVV reduction cuts the search for an excess from 966,467 tuples to 134,647 without losing a possible counterexample.",
  "hypothesis": {
    "idea": "If ν₇(D₂₁)>7, then some genus-21 tuple with every exponent at least 3 has a reduced denominator divisible by 7⁸.",
    "why": "Choose an excess with the fewest marks. If it contains τ₂, pivot there: the DVV divisor is 15, a 7-adic unit, and every merge has fewer marks. Genus-zero splits vanish. For lower-genus terms, Holmes’s bound gives exponent at most ⌊h/3⌋ for h<21 after string and dilaton reduction, so even a product of two such terms has exponent at most 7. Thus no τ₂ pivot can produce the minimal excess.",
    "compute": "Enumerate the 134,647 partitions of 60 with all parts at least 2 and add 1 to each part. Compute the 7-adic denominator exponent by memoized DVV, using exact arithmetic or tracking precision through division. For the first exponent above 7, recompute and report the tuple and exact reduced fraction. If all exponents are at most 7, the reduction and the existing witness establish ν₇(D₂₁)=7."
  }
}
