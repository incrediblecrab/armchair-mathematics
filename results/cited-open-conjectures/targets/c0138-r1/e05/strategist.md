[
  {
    "idea": "A quartic form that already represents a small nonsquare defect may represent the same defect again at a much larger denominator. Look for the second representation without imposing a denominator cutoff.",
    "why": "For k ≤ 109, |d| ≤ 512 and q > 10^7, any admissible solution of p^4 − kq^4 = d wins: p < 4q and M ≥ kq^4/2 give M²/P³ ≥ q²/(256·512³·k) > 1. Thus a large solution is itself decisive, not merely a promising approximation.",
    "compute": "For k in {13,29,61,109}, generate distinct d = x^4 − ky^4 from 1 ≤ x ≤ 16, 1 ≤ y ≤ 4, gcd(x,ky) = 1, retaining 0 < |d| ≤ 512 with |d| nonsquare. Initialize PARI thueinit(X^4-k,1) once per k for an unconditional solve; run thue on each retained d. Keep positive solutions with q ≥ 2 and gcd(p,kq) = 1.",
    "progress_signal": "A completed negative solve closes that (k,d) for every denominator. For a win in any of the three searches, report (s,k,p,q,d,M,P), the positive integer M²−P³, and the exact convergence check (2pq−1)^s < k(2q²)^s < (2pq+1)^s; also check that k is not an s-th power."
  },
  {
    "idea": "Look for a Padé approximation whose numerator and denominator cancel unusually strongly after specialization, for k = t^(s−1)(t+u).",
    "why": "Here k^(1/s) = t(1+u/t)^(1/s). A diagonal Padé approximant supplies high-order agreement, while reducing its raw fraction by a common factor g multiplies the raw score M²/P³ by exactly g^(s+6). There is an arithmetic filter that targets cancellation rather than hoping for it.",
    "compute": "Take s in {4,5,7,11,13} and Padé orders 1 ≤ n ≤ 32. Form A(z), B(z) with coefficient of z^j equal to binom(2n−j,n)·binom(n±1/s,j), plus for A and minus for B. Scale both together to primitive integer coefficients; let b_n be the leading coefficient of B. Test only divisors 2 ≤ t ≤ 4096 of |b_n| and coprime offsets 1 ≤ |u| ≤ min(12,t/2). Reduce tA(u/t)/B(u/t) to p/q and apply the exact gain test. The divisor filter is necessary: since t divides k, coprimality requires t to cancel from the raw numerator, while t^n B(u/t) is congruent to b_n u^n modulo t.",
    "progress_signal": "Record the largest exact reduced score among admissible tuples outside the reported exhaustive boxes, together with (s,n,t,u) so it can be reconstructed. Neither a large cancellation factor nor a small Padé error alone counts as a hit."
  },
  {
    "idea": "Search for a large-degree witness with prime-power radicand k = h^n by finding convergents in the exponent ratio n/s, rather than scanning convergents of each surd.",
    "why": "A win forces |s log(p/q) − n log h| ≤ |d|/M < 1/(M^(1/3)pkq). For p > q ≥ 2 and s ≥ 12, M^(1/3) ≥ 2^(s/3) ≥ s, so |log(p/q)/log h − n/s| < 1/(2s²). Every winning reduced exponent ratio must therefore be a continued-fraction convergent. This allows a complete test over many degrees without prescribing the defect.",
    "compute": "Take 2 ≤ q ≤ 32, q < p < 2q, h in {2,3,5,7}, and gcd(p,hq) = 1. Enumerate convergents n/s of log(p/q)/log h through s = 20000 by quotient-jumping Farey search: comparison with a/b is exactly comparison of p^b with h^a q^b. Keep s ≥ 12 and 2 ≤ n ≤ s−2, excluding the previous n = s−1 family. Set k = h^n and evaluate M²−P³ with integers.",
    "progress_signal": "Report the number of exponent convergents tested and the largest exact M²/P³. A negative result excludes every coprime exponent pair (n,s) in the stated box, not just the degrees at which a conspicuously large partial quotient appeared."
  }
]
