{
  "action": "team",
  "reason": "Test three flat structures not settled by the first round. Sparse paving gives a cheap exact discriminant test; two-line extensions isolate the mixed term missing from the one-line results; pointed 2-sums test a different way of coupling flats.",
  "hypothesis": {
    "idea": "A failure may occur when two changes in flat incidence interact, even though each change separately preserves real-rootedness.",
    "why": "The one-line interlacing certificate controls each one-parameter family, not the family obtained by enlarging two lines. Sparse paving provides a comparison where the dependence on the number of modified hyperplanes is exactly affine.",
    "compute": "1. For sparse paving of ranks 5 and 6, derive Γ=A(N,t)+cB(N,t) from flag counts. Minimize its quadratic discriminant over integers 0≤c≤floor(binomial(N,r−1)/r); for any negative hit, exhibit c circuit-hyperplanes with pairwise intersection at most r−2. 2. In projective geometries, add m and n points by successive principal extensions on two lines, testing intersecting and skew lines separately. Prove the flag-count dependence on m,n before extrapolating from small parameters, then search the mixed term for a root collision. 3. Test pointed 2-sums of unequal-rank factors, including Vámos and small graphic matroids with inequivalent choices of basepoint; vary the basepoint rather than just the factor sizes. For any hit, independently recompute H* from the signed contraction recurrence and give an exact discriminant or Sturm certificate of a nonreal pair."
  }
}
