{
  "action": "swarm",
  "reason": "Start with ranks 5 and 6, where the palindromic polynomial reduces to a quadratic discriminant test. Search several distinct flat-lattice structures rather than spending the first round on one family.",
  "hypothesis": {
    "idea": "Test whether concentrating many flats in one part of a matroid can destroy real-rootedness. Search nested matroids with two dense flats, truncations of direct sums of unequal uniform matroids, graphic matroids formed by gluing cliques along a clique, and restrictions of finite projective geometries. Use uniform and Boolean matroids as controls.",
    "why": "For rank r = 5 or 6, write H*(x) = a(1+x)^(r-1) + b x(1+x)^(r-3) + c x²(1+x)^(r-5). When c ≠ 0, real-rootedness requires b² − 4ac ≥ 0: a nonreal root of a + bt + ct² cannot come from a real x under t = x/(1+x)². Thus the exact integer margin identifies both failures and families worth pursuing.",
    "compute": "Use the recurrence Σ_{F≤U≤G} (−1)^d (1+x+⋯+x^d) H*_{UG}(x) = (−x)^rk(F,G), where d = rk(F,U). It follows directly by setting A = ζ^sgn and B = (ζ^rev)^sgn: the dual kernel is B⁻¹A, so ((A−xB)/(1−x))H* = B. Group equivalent contractions for structured families. For any failure, retain an explicit matroid and parameter, recompute its polynomial independently by Möbius inversion and the original reduced-kernel recurrence, and report the exact discriminant or Sturm certificate."
  }
}
