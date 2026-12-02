{
  "action": "extremes",
  "reason": "Search for the smallest failure by total degree D. The initial-row reduction preserves D, so exhausting column shapes through a cutoff tests every minor through that degree, including all interior coefficient layers. Another gap certificate at m=12,13 would not extend the layers already covered.",
  "hypothesis": {
    "idea": "A failure missed by the scans could occur at an interior monomial of a minor with several unequal column gaps. Test all such shapes rather than guessing a gap pattern.",
    "why": "With initial rows, write j_k=k+e_k for k=0,…,r−1. Then 0≤e_0≤⋯≤e_(r−1) and Σe_k=D−r(r−1). These partitions enumerate the search exactly. By the Littlewood–Richardson reduction, a negative coefficient in any degree-D minor forces a negative coefficient in an initial-row minor of the same degree.",
    "compute": "Sweep D in increasing order through 56, where rank eight first enters. Skip rank one, which is positive by (8.1). For each shape, compute det[P_(i+j)(1;B,B^(D+1))] exactly with a power of two B>2r!(D+1)^D. The unsigned determinant expansion at x=a=b=1 is at most r!(D+1)^D, so balanced base-B digit u+(D+1)v recovers [x^(D−u−v)a^u b^v] without sign ambiguity. Independently recompute the first negative by polynomial arithmetic and retain I,J, the monomial, and its signed coefficient. If none appears, report the largest fully exhausted D and shape counts by rank."
  }
}
