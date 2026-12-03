{
  "action": "deepen",
  "reason": "The near miss \(A_8/\\mathrm{AGL}_3(2)\) suggests a uniform test: its entire derangement mass \(13/45\) comes from cycle types having a power that is a single 3- or 5-cycle. Jordan’s theorem excludes those types from every proper subgroup primitive on the eight letters, without needing a class fusion.",
  "hypothesis": {
    "idea": "Use Jordan’s prime-cycle theorem to exclude proper primitive subgroups of the natural alternating groups \(A_n\), then test the exceptional degrees exactly.",
    "why": "If a permutation has one p-cycle and no other cycle of length divisible by p, some power is a single p-cycle. For prime p ≤ n−3, no proper primitive subgroup of \(A_n\) contains it. At n=8 the four certified cycle types are (5,3), (5,1³), (3,2²,1), and (3,1⁵); their masses sum to 13/45, already above 89/325.",
    "compute": "For large n, take primes √n < p ≤ n/3. Use the first two inclusion–exclusion terms for the presence of a p-cycle, subtracting the mass with a second cycle of length divisible by p. The reciprocal-prime sum tends to log 2 and the collision correction tends to zero; obtain an explicit cutoff. Below it, use parity-aware cycle counts to identify degrees where the sieve is insufficient. Only there enumerate primitive maximal embeddings and sum the exact missed A_n class sizes, respecting split classes. A low sieve subtotal is not a counterexample."
  }
}
