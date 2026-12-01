{
  "action": "deepen",
  "reason": "The smallest reported root gap occurs for a rank-14 quadric at q=31. Changing one hyperplane section can perturb that example by far more than a single point deletion while preserving enough symmetry for an exact calculation. The gap identifies where to search; it is not evidence of a counterexample by itself.",
  "hypothesis": {
    "idea": "Take the point matroid in PG(r−1,q) of a nondegenerate diagonal quadratic form Q. Outside a marked hyperplane H, retain exactly the isotropic points. Inside H, retain any union of the three classes Q=0, Q a nonzero square, and Q a nonsquare. These classes are independent of the projective representative. Test both determinant classes and H=w⊥ for each available class of nonzero normal w.",
    "why": "One mask recovers the original quadric as a control. Replacing its isotropic hyperplane section by a square or nonsquare section can add a number of points comparable to the size of the original quadric, all in one flat. This changes flag counts in a different way from increasing q and may push a close root pair off the real axis.",
    "compute": "Check the orbit calculation against direct flat enumeration at (r,q)=(6,3), then prioritize (14,31) and neighboring ranks and primes. Count downward subspace incidences by isometry type of (W,Q restricted to W,W∩H), including nonflats in hyperplane walks. The retained points span W exactly when every hyperplane of W contains strictly fewer retained points than W; use this to filter flats before computing H*=B⁻¹D. For any hit, retain the explicit form, normal, mask and polynomial, and certify it by showing that, after removing factors of x, the square-free degree exceeds the exact Sturm count on (−∞,0)."
  }
}
