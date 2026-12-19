{
  "action": "deepen",
  "reason": "A single cutoff handles all equal-totient quartic units without per-polynomial root disks. Below it, factoring the sums directly tests for counterexamples of every factor degree, not just four.",
  "hypothesis": {
    "idea": "No distinct equal-totient pair has a monic non-cyclotomic quartic divisor of constant 1. It suffices to search common totients D < 342.",
    "why": "Let R=100/71. For a reciprocal quartic, the trace y=x+1/x satisfies a monic integer quadratic. A nonreal trace has |Im y|≥√3/2 by its discriminant, but the root annulus gives |Im y|≤R−1/R<√3/2. Thus the traces are real; since the sum has no real roots, all four roots lie on the unit circle, so the quartic is cyclotomic. For a nonreciprocal quartic F=x⁴+ax³+bx²+cx+1, the conjugate-pair moduli are ρ and 1/ρ, with ρ>1. Comparing the root sum and inverse-root sum gives 1≤|a−c|≤4(ρ−1/ρ), hence ρ>9/8. The Mahler measure is ρ², and each of the four roots contributes less than 18 to the Möbius-product log loss because 1/ρ<8/9. Thus log|Res(F,Φ_n)|>2D/9−72. At D≥342 this exceeds log 16, contradicting the equal-totient resultant bound of 1 for ordinary pairs and at most 2⁴ for odd doublings.",
    "compute": "Enumerate all inverse-totient groups with D<342 and factor each distinct pair's sum exactly over Q. Strip every cyclotomic factor with multiplicity and retain the scalar. For any split, return the indices, exact product identity, and certificates that both remaining factors are non-cyclotomic. Otherwise report the group and pair counts; a negative search closes the equal-totient quartic-unit case for all indices."
  }
}
