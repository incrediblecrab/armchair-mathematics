{
  "action": "deepen",
  "reason": "Rank 4 gives a targeted test: two boundary families not related by row reversal have exactly the same proposed product. A single coefficient separating their admissible-partition counts would force a failure of the explicit formula.",
  "hypothesis": {
    "idea": "Test whether the boundary vectors A=(0,0,t,2,0) and B=(1,0,t,1,0) give different counts for some t≥0. In A, both units outside the middle label occupy one interior boundary vertex; in B, they are split between that vertex and an endpoint.",
    "why": "Both have k=t+2 and modulus M=2t+12. Substituting either vector and folding each theta exponent a to min(a,M−a) gives the same multiset: 1, 2, 3, 4, t+1, t+2, t+3, t+4, t+4, t+5, t+5, t+6. Since θ(q^a;q^M)=θ(q^(M−a);q^M), the predicted products agree in every degree, not just through a cutoff.",
    "compute": "Start with t=0 through degree 36 (three periods), then test t=1,2,3 through 2M. Compare both exact path counts with the common product. At the first mismatch, independently enumerate the admissible partitions at that degree and report the boundary, degree, LHS count and RHS coefficient. Treat it as a refutation of Primc’s weaker claim only if the same boundary also yields unequal Euler exponents one modulus apart."
  }
}
