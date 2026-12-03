[
  {
    "idea": "Test whether the power-bearing side is a single prime power T = ℓ^(st+r), with no restriction on the defect.",
    "why": "For fixed p and T, taking q = ℓ^t and k = ℓ^r, with 1 ≤ r < s, minimizes P because kq = T/q^(s−1). A winner must have |q·k^(1/s)−p| < 1/(2q). Thus digits t+1 through 2t after the radix point of ℓ^(r/s), in base ℓ, must be all zero or all ℓ−1. This tests thousands of denominator exponents at once rather than lifting a prescribed defect.",
    "compute": "Take s in {4,5,7,9,11}, primes ℓ ≤ 61, and L = 8192. For each r compute floor((ℓ^(2Ls+r))^(1/s)) by integer root extraction; it supplies all 2L digits exactly. Scan constant-digit runs for every 1 ≤ t ≤ L. For a zero run take p = floor(ℓ^t·ℓ^(r/s)); for an ℓ−1 run take its ceiling. Reject ℓ dividing p and compare M² with P³ exactly.",
    "progress_signal": "Report the largest t surviving the digit test and any positive M²−P³ with its tuple. No positive difference excludes this entire prime-power window, not just defects ±1 or ±2."
  },
  {
    "idea": "Look for a binomial Padé approximant whose numerator and denominator acquire an exceptionally large common divisor on specialization.",
    "why": "Padé approximation supplies a small real error; cancellation can make the denominator unusually small for that error. If a raw pair (U,V) reduces by g, its exact ratio M²/P³ increases by g^(s+6): M falls by g^s and P by g^(s+2). The reduced ratio, not the size of g alone, decides the test.",
    "compute": "Use s in {5,7,9}, reduced centers u/v with 2 ≤ v ≤ 24 and 4v < u < 16v, and both integers k bracketing (u/v)^s. For k > 15000 not an s-th power, set x = (kv^s−u^s)/u^s. Precompute the diagonal [n/n] Padé fractions for (1+x)^(1/s), 1 ≤ n ≤ 12, by exact Taylor matching through degree 2n. Evaluate at x, multiply by u/v, and reduce to p/q. Test q > 10^10 and gcd(p,k) = 1 using the actual D = |p^s−kq^s|.",
    "progress_signal": "Rank distinct reduced candidates by exact M²/P³. For any ratio above one, report the seed, Padé order, reduced tuple, and the integer Legendre certificate (2pq−1)^s < k(2q²)^s < (2pq+1)^s."
  },
  {
    "idea": "Search for a high-degree resonance with p = q+1 and small squarefree composite k, solving for the exponent rather than scanning degrees.",
    "why": "Here the only plausible exponent is near (q+1/2)·log k. The necessary defect bound gives |(1+1/q)^s−k| < q^(−s/3−2), so for s ≥ 12 a winner must satisfy |s·log(1+1/q)−log k| < q^(−6). This puts every possible exponent in one narrow interval without imposing a height ceiling.",
    "compute": "For 10000 ≤ q ≤ 250000 and k in {6,10,14,15,21}, skip gcd(q+1,k) > 1. Enclose log k with certified 160-bit rational endpoints and log(1+1/q) between the fourth and fifth alternating Taylor sums. Using outward rational arithmetic, enumerate the integers in (log k ± q^(−6))/log(1+1/q). For each s ≥ 12 retained, compute both powers and M²−P³ exactly.",
    "progress_signal": "Count intervals containing an integer separately from actual wins. If none wins, the exclusion covers every s ≥ 12 for these q and k, including degrees far beyond the logged height scan."
  }
]
