{
  "action": "deepen",
  "reason": "Target n=11 over the rationals rather than testing F₇ alone. One rational 22-circuit at k=18 would settle this half-length in every prime characteristic except those dividing an increment numerator or denominator.",
  "hypothesis": {
    "idea": "Force a degree-five factor in the determinant equation, then test whether the resulting matrix factors into 22 nonzero alternating increments.",
    "why": "Set s=z², B=(s−1)⁵ and H=c²/(1+c). For rational c outside {0,−1,−2}, F=H+s(Hs⁵−D)D vanishes at s=1, D=c, and its derivative in D there is H−2c≠0. Thus there is a unique polynomial D of degree <5 with D(1)=c and B dividing F. This guarantees the determinant identity; it leaves the nonzero-increment condition to test.",
    "compute": "Try c=1 first, then other small rational values. Compute D modulo (s−1)⁵ by successive coefficient lifting. Set C=F/B and form M=[[1+s⁶(Hs⁵−D),z¹¹B],[z¹¹C,1+s⁶D]]. Peel alternating upper and lower shears with off-diagonal entry uz. Require exactly 22 nonzero rational increments and verify their product equals M. Replay the word from the zero edge using (1) at k=18; report the word, exact closure, and exceptional primes. Failure to peel excludes only that parameter, not a circuit."
  }
}
