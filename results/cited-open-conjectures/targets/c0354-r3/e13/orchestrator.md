{
  "action": "deepen",
  "reason": "Test unrestricted slack H=13. A single boundary pin reduces to an intersecting-family problem on one shell, giving an inexpensive exact upper bound. This leaves the weighted clique search for the no-pin cases and any single-pin cases where the bound is inconclusive.",
  "hypothesis": {
    "idea": "For a short pin S_i, put c=7−i, x=p+2i and y=q+2c−1. Compatibility with the pin forces every member to omit at most i points from the first x coordinates and include at most c from the last y. Only the shell with exactly c inclusions can violate the union condition. Long pins follow by reverse complementation.",
    "why": "On that shell, write a member as (U,V), its left omissions and right inclusions. Two members are compatible exactly when their U sets intersect or their V sets intersect: disjoint c-sets leave only q−1 common right omissions. At fixed |U|=j, the direct-product Erdős–Ko–Rado bound therefore gives density at most max(j/x,c/y), since x≥2j and y≥2c. This does not assume whole-cell symmetry.",
    "compute": "Bound each pinned family by S(x,i)S(y,c−1)+binom(y,c)·Σ_{j=0}^i binom(x,j)max(j/x,c/y), using exact arithmetic. Discard cases at or below P. Apply the logged cutoff and interior-weight filter to the no-pin cases, then use weighted conflict covers and branch only where a cover exceeds P; prioritize (2,2), (2,3), (2,4) and (3,3), where H=12 was tight. A bound above P is not a counterexample: require an explicit compatible profile list, check every pair including diagonals, and verify that its exact binomial weight strictly exceeds P."
  }
}
