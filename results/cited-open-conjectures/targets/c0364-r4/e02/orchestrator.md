{
  "action": "extremes",
  "reason": "A smallest-rank counterexample cannot lie on a proper Horn factorization facet: there the coefficient factors at every scale, and since 3 is prime, one factor is 1 and stays 1 by Fulton's theorem. This narrows the search without discarding a smallest-rank witness.",
  "hypothesis": {
    "idea": "Search for a Horn-indecomposable triple with base coefficient 3 whose real hive polytope has dimension at least 3. Prioritize nonribbon triples with repeated parts and small positive gaps between distinct parts.",
    "why": "Hive dimension gives a decisive test. In dimension at most 2, the stretching polynomial is determined by its values at 0, 1 and 2, so the doubled count settles even the collinear cases. In dimension at least 3, neither proposed polynomial can hold.",
    "compute": "Enumerate ranks 5–9 in increasing order, initially restricting adjacent part gaps to 0, 1 or 2. Keep exact base-three hits off proper Horn factorization facets. Compute the doubled count and the affine dimension by exact hive linear programming. Report a doubled count outside {5,6} immediately. For a higher-dimensional hit, extract four affinely independent feasible hives with common denominator q. At scale kq their k-fold sums after clearing denominators give at least binom(k+3,3) distinct integral hives; choose an explicit k for which this exceeds binom(kq+2,2). This certifies failure of both laws at the same scale."
  }
}
