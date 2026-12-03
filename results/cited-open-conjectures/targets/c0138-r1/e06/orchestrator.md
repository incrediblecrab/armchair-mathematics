{
  "action": "extremes",
  "reason": "The quintic search excludes every radicand through q = 3,000, but above degree 10 even small denominators lack comparable coverage. The prime-power scan does not cover the nearest integer k when it has several prime factors. This gap can be tested without guessing k or the defect.",
  "hypothesis": {
    "idea": "Look for a small reduced fraction p/q whose s-th power is exceptionally close to an integer, allowing every radicand rather than only prime powers.",
    "why": "Writing M = min(p^s,kq^s), a win forces |(p/q)^s − k| < M^(2/3)/(kq^s·pq) ≤ 1/(pq·M^(1/3)). Thus only the nearest integer can win, and the window shrinks exponentially with s for fixed p/q. Small denominators are the most informative place to extend the degree range.",
    "compute": "Exhaust the union of three boxes: 2 ≤ q ≤ 256 for 6 ≤ s ≤ 16; q ≤ 64 for 17 ≤ s ≤ 64; q ≤ 16 for 65 ≤ s ≤ 1024, always with q ≥ 2. For each (q,s), enumerate coprime p > q up to the exact cutoff p³(p^s−1) < q^(3s−3); the left side is increasing, so stop at the first failure. Obtain the nearest k by integer division of p^s by q^s. Require k ≥ 2 and gcd(p,k) = 1, then compare M² with (|p^s−kq^s|pkq)³ exactly. For a win, certify irrationality and convergence by integer powers; otherwise report completed ranges, eligible counts, and the strongest exact score above degree 10."
  }
}
