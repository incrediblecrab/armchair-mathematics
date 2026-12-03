{
  "action": "deepen",
  "reason": "A first win at N=55 forces one of only eight boundary patterns. Each gives a genus-two curve that tests a common slope for all six boundary hits, even when the indices have no equal-sum symmetry.",
  "hypothesis": {
    "idea": "The boundary patterns alone may exclude a win at N=55, or reduce it to finitely many progressions that can be counted exactly.",
    "why": "Both endpoints must be hits, since 13 hits in 54 terms are excluded. The 51-term bound forces at least three hits in each of 0..3 and 51..54; four consecutive squares are impossible. Thus the missing indices are j and 51+k, with j in {1,2,3} and k in {0,1,2}. Sliding the 51-term window forces j>=k: otherwise the window starting at j+1 omits both misses and contains 11 hits. This leaves eight ordered cases.",
    "compute": "Budget 24 runs for the eight cases. For each six-hit set I, put t=q/a>0. Every 1+d*t for d in I is a rational square, so test the genus-two curve y²=product(1+d*t for d in I minus {0}). Use certified Jacobian rank bounds and, where rank is at most one, torsion enumeration or Chabauty with a Mordell–Weil sieve to certify the rational points. For each surviving positive t=A/B in lowest terms, count exact squares among B+n*A for 0<=n<=54 in the primitive case. A count of 13 beats the benchmark of 12. Mark any curve without a completeness certificate unresolved, not excluded."
  }
}
