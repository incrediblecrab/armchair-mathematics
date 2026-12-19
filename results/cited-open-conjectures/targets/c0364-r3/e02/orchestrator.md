{
  "action": "deepen",
  "reason": "The noncollinear case has a decisive test: the three tableaux already supply the quadratic count at every stretch, so one rational feasible point outside their triangle disproves both formulas. Testing only at M=2 could miss it.",
  "hypothesis": {
    "idea": "A general LR row-count polytope with exactly three noncollinear integral tableaux strictly contains their triangle.",
    "why": "If v lies outside the triangle and q clears its denominators, qv is a tableau at stretch q distinct from every sum of q base tableaux. Noncollinearity makes those binom(q+2,2) sums distinct, so the stretched count exceeds both proposed values.",
    "compute": "Search ranks 5 and 6 in increasing outer size, enumerating base tableaux exactly and retaining triples with three noncollinear row-count vectors A,B,C. For each, use exact rational LP to test whether the LR inequalities force membership in aff(A,B,C), then whether they force all three barycentric coordinates to be nonnegative within that plane. On the first violation, report the partitions, the exhaustive three base tableaux, the rational witness v, its denominator q, and the violated triangle equation or inequality. Verify qv directly against the stretched LR conditions."
  }
}
