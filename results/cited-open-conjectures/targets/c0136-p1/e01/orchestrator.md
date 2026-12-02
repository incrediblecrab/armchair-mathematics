{
  "action": "team",
  "reason": "The two ways the formula can fail need different certificates: one intersection number can exceed the predicted exponent, but a shortfall requires bounding every denominator at the chosen genus.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a first low-genus shortfall, an excess where the predicted exponent jumps, and an existing proof covering this definition of D_g.",
    "why": "The dimension condition gives ∑(a_i−1)=3g−3. Since a_i≥2 and the markings are symmetric, partitions of 3g−3 enumerate every potentially nonzero integral exactly once up to permutation.",
    "compute": "1. Starting at g=2, use the exact DVV recursion on every partition, reduce the fractions, and compare the factored denominator LCM with the prediction, including unexpected prime factors. 2. Independently test g=k(p−1)/2 and its neighboring genera using exact n-point formulas; retain any individual fraction whose denominator exceeds the bound. 3. Check the source paper and later results for a proof, verifying that the range of primes, genera, and allowed insertions agrees."
  }
}
