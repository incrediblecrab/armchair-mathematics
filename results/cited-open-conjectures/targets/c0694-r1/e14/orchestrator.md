{
  "action": "deepen",
  "reason": "The degree-64 pair witness has only three nontrivial transpose orbits. That makes it practical to search for an integer class-count statistic whose variance is smaller than any integer-valued variable with its mean can have. Unlike the Young-subgroup tests, this allows signed combinations of classes. A violation would exclude the witness, not by itself prove the conjecture.",
  "hypothesis": {
    "idea": "Some integer combination of even cycle-class counts has nonintegral mean but too little variance under the proposed pair distribution.",
    "why": "For uniform v in A₆₄, let X(v)=Σ_C a_C |E∩vC| with integer coefficients. Put k=Σ_C a_C|C| and θ_j=Σ_C a_C|C|χ_j(C)/d_j. Then E[X]=k/2016 and Var(X)=Σ_j w_j θ_j²/2016, using the three nontrivial orbit weights. If r=k mod 2016, integrality forces 2016 Σ_j w_j θ_j² ≥ r(2016−r), since (X−⌊E[X]⌋)(X−⌈E[X]⌉) is always nonnegative.",
    "compute": "Generate the lattice of (k mod 2016, θ₁, θ₂, θ₃) from even classes, starting with small supports including 7-cycles. Retain the integer class coefficients during Hermite reduction. For each attainable nonzero residue, search the bounded ellipsoid for a strict violation using exact rational arithmetic; enlarge the class set if needed. Verify any separating statistic directly from its cycle types, then add its inequality to the unrestricted Fourier LP with all zero-content shapes restored."
  }
}
