{
  "action": "deepen",
  "reason": "The consecutive-minor Newton test can be extended to arbitrary gaps. Near the highest x-degree, a finite exact computation can certify a coefficient for every pair of index lists of a given rank, rather than sampling more shifts.",
  "hypothesis": {
    "idea": "Let R=r(r−1)/2, d=R+k, and F=[a^p b^(d−p)]D(1;a,b). Test whether Q=F/(V(I)V(J)), where V is the positive Vandermonde product, has nonnegative multivariate Newton coefficients in s=i₁+j₁ and the successive row and column gaps minus one.",
    "why": "By Newton's identities and power summation, the degree-m part of P_n(1;a,b) is polynomial in n of degree at most 2m, including at n=0. Thus F has total index degree at most 2d. Alternation supplies both Vandermonde factors, leaving Q of degree at most 2k in the shift and gap variables. Nonnegative Newton coefficients would prove F≥0 for every admissible shift and gap pattern.",
    "compute": "Start with r=4, k=1,2,3 and r=5, k=1,2, for every 0≤p≤floor(d/2). Evaluate Q exactly on the nonnegative lattice simplex |u|≤2k and recover all mixed forward differences at zero. If a difference is negative, use its support to select gap patterns and evaluate F directly: only a negative F at explicit integer indices, with monomial x^(sum(I)+sum(J)−d)a^p b^(d−p), is a counterexample."
  }
}
