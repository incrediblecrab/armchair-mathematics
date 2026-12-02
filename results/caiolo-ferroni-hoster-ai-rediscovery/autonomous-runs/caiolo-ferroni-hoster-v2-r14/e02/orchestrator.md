{
  "action": "extremes",
  "reason": "The previous searches found common root separators even when roots collided in a limit. A sharper target is a family where overlapping flat constraints grow at different rates: a failure of log-concavity in the leading terms would predict a finite counterexample and identify which parameters to test.",
  "hypothesis": {
    "idea": "Test transversal matroids with unequal block sizes on overlapping supports. Start with three disjoint triples A, B, C of slots and four blocks supported on A∪B, B∪C, C∪A, and A∪B∪C. Independence means the chosen elements can be matched to distinct slots. Give block i multiplicity c_i t^{a_i}, with small positive integer c_i and exponents a_i in {0,1,2,3}.",
    "why": "Each pair support imposes a rank-six constraint, and the three constraints overlap without being nested. At rank nine, Γ is a quartic. Writing g_j=[z^j]Γ and d_j=deg_t g_j, any inequality 2d_j<d_{j-1}+d_{j+1} forces a Newton inequality to fail for large t. If the degrees tie, the leading coefficients can still violate the normalized Newton inequality.",
    "compute": "Aggregate flats by their four block counts. For a count vector b, its rank is min_J (|∪_{i∈J} S_i| + Σ_{i∉J} b_i), where S_i is block i's support; flatness is tested by adding one available element from each unfinished block. Count flags with binomial multiplicities and compute Γ exactly. For promising scalings, double integer t until an exact Newton violation or Sturm count certifies failure. Before reporting a hit, recompute H* independently by the signed reversed characteristic-kernel recurrence at that explicit parameter."
  }
}
