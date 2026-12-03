{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Half-length 20 is the first unresolved case after the verified range. Its repeated-root construction has a useful specialization: after rescaling, the peel starts from (Y¹⁰,(1−Y)⁹), so generic degree drops can be checked exactly before searching finite fields.",
  "hypothesis": {
    "idea": "A few rational specializations of one even-half family, together with finite-field repairs at their common bad primes, certify girth 40 at k=35,36 for every q≥4.",
    "why": "Put b=(1−Y)⁹ and a=(1−d²)/d. Modulo b, solve d²E²+(1−d²)Y¹⁰E=1 with E(1)=1. The derivative at Y=1 is 1+d², so the lift is regular at d=0. Taking deg E<9 and D=dE+(1−dE(0))b gives D(0)=1 and D(D+aY¹⁰)≡1 mod b. For A=D+aY¹⁰, the scaled row dA specializes to Y¹⁰. Scaling does not change peel degrees for d≠0; the terminal constant of the scaled row is d, so its vanishing at the limit is not a failed pivot.",
    "compute": "Check the limiting peel over Q through the last nonconstant row. Then try d=2,3,… with d(d²−1)(d²+1)≠0, peel (A,b), append the negative half, and replay (1) at k=36. Take the gcd of the successful words’ bad-reduction products to isolate residual primes. Characteristics 2 and 5 already lift from half-lengths 10 and 4. For other residual characteristics, try every admissible d in each non-inherited field below 3006, then switch to unrestricted factorization if necessary. Only exhaustive exclusion of legal closures, not failure of this family, counts as a counterexample."
  }
}
