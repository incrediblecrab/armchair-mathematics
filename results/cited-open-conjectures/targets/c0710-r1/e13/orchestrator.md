{
  "action": "deepen",
  "reason": "The pair certificate does not need four distinct anchors. Two collisions sharing a root give an easier three-anchor calculation. If that calculation excludes 13 hits, a finite sign test could eliminate the entire ten-odd-prime tier at N=57 without bounding the primes.",
  "hypothesis": {
    "idea": "Every 13-row, 11-column sign matrix has a column partition S,T such that each side has at least two distinct colliding row pairs. A pair collides when its projected rows agree up to overall sign; the pairs may share a row.",
    "why": "The divisors D(S)=2∏_{j∈S}B_j and D(T) multiply to G, so one has D²≥G. On that side, disjoint pairs are covered by the reported replay. Overlapping pairs give three roots that can be signed to agree modulo D.",
    "compute": "First replay overlapping pairs. Let D' be the gcd of the signed differences and write the three signed roots as x, x+hD', x+kD', choosing the first two positive and increasing. For their index offsets 0,P,R, set λ=G/D'²≤1. Then λ=hk(k−h)/(hR−kP) and x/D'=(λP−h²)/(2h). Enumerate offsets of span ≤56, 1≤h≤7 and 0<|k|≤57 with k≠h and gcd(h,k)=1. These bounds follow because the normalized root width w satisfies 1≤h≤w≤√56 and 2y_max/D'≤56/w+w≤57. Count rational squares exactly in every 57-term window containing the anchors. If none wins, use SAT to seek a sign matrix for which every complementary projection pair has a side with at most one collision. Require a checkable UNSAT certificate for a tier exclusion; a SAT witness is only a limit of the sign test, not a counterexample."
  }
}
