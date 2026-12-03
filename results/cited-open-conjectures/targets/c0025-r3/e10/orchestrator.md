{
  "action": "deepen",
  "reason": "A Jordan prime-cycle sieve can test all remaining alternating-group stabilizers at once. It needs no subgroup library and can reduce the infinite family to explicit small degrees.",
  "hypothesis": {
    "idea": "For all but a few small n, more than 89/325 of A_n elements have a power that is a single p-cycle for some prime p ≤ n−3. Jordan's theorem makes every such element a derangement for every proper stabilizer primitive on the natural letters.",
    "why": "A p-cycle can be isolated by powering if no other cycle has length divisible by p. For primes between √n and (n−2)/2, the expected number of prime cycles tends to log 2, while the probability cost of another cycle with length divisible by the same prime tends to zero.",
    "compute": "Take P = {primes √n < p ≤ (n−2)/2} and S = Σ_{p∈P} 1/p. Certify the lower bound S − S²/2 − 2Σ_{p∈P} H_{⌊n/p⌋}/p² by Bonferroni on marked cycles. Two marked prime cycles leave at least two letters, so their factorial moments in A_n agree with those in S_n; the factor 2 covers parity in the collision term. Use explicit prime-reciprocal bounds for n ≥ 10^6 and certified prefix sums below that cutoff. At inconclusive small degrees, count even cycle types using all primes p ≤ n−3, then test individual primitive stabilizers only where that exact sieve still falls short."
  }
}
