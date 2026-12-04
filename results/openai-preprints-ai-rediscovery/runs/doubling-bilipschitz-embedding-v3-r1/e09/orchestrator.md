{
  "action": "deepen",
  "direction": "P",
  "reason": "Remove the exponent dependence in the abelian-orbit result, starting with cyclic groups of order 2^m. This tests whether subgroup folding can coexist with long cyclic segments. The target is a dimension and distortion bound depending only on b, not on m.",
  "hypothesis": {
    "idea": "Use the exact orbit formula d(0,t)^2 = 4 Σ_j w_j sin²(πjt/2^m), with w_j ≥ 0. First handle metrics monotone in cyclic distance: retain dyadic scales where d(0,r)/r drops by a fixed factor, and combine circle coordinates from separated retained scales. Then test whether folding small subgroups reduces nonmonotone metrics to such charts.",
    "why": "On a long run where d(0,r)/r barely changes, one coarse circle coordinate can witness every shorter increment in the run. Doubling controls how many scales can pass without d(0,r) growing in the monotone case. The real test beyond that case is a short metric increment at a large cyclic offset; monotonicity must not be assumed for general Fourier weights.",
    "compute": "Prove the monotone chart bound with constants independent of m. For the folding step, enumerate sparse frequency supports on small cyclic groups and compute ball diameters, generated subgroups, and quotient separations. Test whether a failure of monotonicity yields a subgroup whose diameter is small relative to the separation of its cosets; check this before attempting recursive gluing."
  }
}
