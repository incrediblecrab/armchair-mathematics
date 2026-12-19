{
  "action": "extremes",
  "reason": "The projective-point actions of PSL₃(2) and PSL₃(4) attain 2/7, only 27/2275 above the bound. The point-action result does not settle intermediate-dimensional subspaces: an element with no invariant line can still fix a plane. These actions admit an exact search without subgroup fusions.",
  "hypothesis": {
    "idea": "Test PSLₙ(q) on k-dimensional subspaces over small fields, starting with k=2 and then scanning 2 ≤ k ≤ n/2.",
    "why": "The test depends only on the characteristic polynomial, not the Jordan blocks. If the polynomial is ∏ f^m_f, the attainable invariant-subspace dimensions are exactly the sums ∑ a_f deg(f) with 0 ≤ a_f ≤ m_f. In particular, a plane derangement has no quadratic factor and total linear-factor multiplicity at most one.",
    "compute": "Start with q=2,3,4 and n≤24. In the GL cycle index, aggregate each irreducible of degree d at multiplicity m with weight q^(−dm)/∏_{i=1}^m(1−q^(−di)). Track determinant and attainable dimensions, grouping irreducibles by degree and constant term. Sum the determinant-one weights missing k and multiply by q−1; this gives δ for PSL because scalars fix every subspace. Check the two known 2/7 point cases, then report the minimizing (n,q,k), its exact fraction, and the sign of 325D−89|PSLₙ(q)|."
  }
}
