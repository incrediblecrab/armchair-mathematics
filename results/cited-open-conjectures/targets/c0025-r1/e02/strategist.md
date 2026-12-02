[
  {
    "idea": "Resolve Fi24′/Fi23 through its rank-three permutation character rather than an inferred subgroup fusion.",
    "why": "The existing lower bound of 1/4 leaves a gap of 31/1300. The Fischer graph identifies the character independently of that bound: its two nonconstant adjacency eigenspaces have dimensions 57477 and 249458.",
    "compute": "In the ordinary character table of the full Fischer group Fi24′:2, form the rank-three character 1 + χ57477 + χ249458 and restrict it to Fi24′. If degree labels give multiple candidates after restriction, distinguish them by counting fixed points of class representatives in the ATLAS degree-306936 action. Sum the Fi24′ class sizes on which the identified character is zero.",
    "progress_signal": "Return the zero-class labels, their total size D, and 325D − 89|Fi24′|. A negative integer certifies a counterexample; a nonnegative one closes this action."
  },
  {
    "idea": "Test both maximal parabolics of the triality group ³D₄(2), on the 819 points and 2457 lines of its generalized hexagon.",
    "why": "Neither stabilizer contains an element of order 13. The Sylow 13-normalizer is 13:4, so these derangements contribute exactly 3/13 in each action. The decisive question is whether all other missed classes together contribute less than 14/325; the two parabolics need not give the same answer.",
    "compute": "Use the two primitive permutation models of order 211341312. In each, take the stabilizer H of point 1 and compute its conjugacy classes. For each H-class C, count the fixed points F of its representative in that model. Compute δ = 1 − (Σ_C |C|/F)/|H|. This needs neither ambient class fusion nor enumeration of G.",
    "progress_signal": "Report δ − 3/13 separately for the two degrees. A value strictly below 14/325 identifies the counterexample; the stabilizer class sizes and fixed-point counts certify it."
  },
  {
    "idea": "Target the negative quadratic-determinant correction in odd-field PSL plane actions: q in {3,7,11}, n ≡ 4 mod 8, 4 ≤ n ≤ 60, and gcd(n,q−1) = 2.",
    "why": "Scalar multiplication eliminates every nontrivial determinant character except the quadratic one in these ranks. Its correction is negative precisely for n ≡ 4 mod 8, so this tests the ranks where conditioning on determinant one can actually lower the derangement proportion.",
    "compute": "Set P_Q(t) = Σ_{j=0}^n (−t)^j / ∏_{i=1}^j(Q^i−1). Compute δ as the coefficient of u^n in ((1+u)/(1−u)) P_q(u)^(q−1) P_(q²)(u²)^((q²−q)/2) + P_(q⁴)(u⁴)^((q²−1)/4), using truncated rational polynomials. The first term excludes quadratic factors and permits at most one linear factor counted with multiplicity. The second is the signed correction: among irreducible quadratics the square- and nonsquare-norm counts are (q−1)²/4 and (q²−1)/4. Central scalars do not change which planes are fixed.",
    "progress_signal": "The calibration case (n,q) = (4,3) must give 33/65. Report the exact minimum and its parameter; only a coefficient strictly below 89/325 refutes the bound."
  }
]
