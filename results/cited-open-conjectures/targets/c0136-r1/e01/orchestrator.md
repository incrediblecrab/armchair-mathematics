{
  "action": "team",
  "reason": "Test both ways equality can fail. One integral can certify an exponent above the prediction, but an exponent below it requires controlling every admissible integral at that genus.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small-genus discrepancy, an excess denominator just before a predicted exponent jump, or an existing proof of equality.",
    "why": "The dimension constraint makes the small-genus search exhaustive: up to permutation, the nonzero candidates are indexed by partitions of 3g-3 with parts a_i-1. Just before a jump, an integral carrying the next power of p would be decisive.",
    "compute": "1. For 2≤g≤10, evaluate every partition by exact DVV recursion, form the denominator LCM, and compare its factorization with the prediction, including unexpected primes. 2. At g=k(p-1)/2-1≥2 for p=5,7,11,13 and 1≤k≤4, test all admissible two-point integrals using the two-point generating function; retain any reduced denominator divisible by p^k. 3. Check the source paper and subsequent results for a proof of either inequality, verifying that their denominator invariant agrees with the stated D_g."
  }
}
