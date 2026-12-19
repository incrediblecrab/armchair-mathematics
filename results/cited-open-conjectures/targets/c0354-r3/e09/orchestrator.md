{
  "action": "deepen",
  "reason": "Test slack H=11 without assuming a product structure. A pinned boundary profile reduces the only difficult rank to an ordinary intersecting-family problem, giving an exact pruning bound before the clique search.",
  "hypothesis": {
    "idea": "At H=11 the unrestricted maximum still equals P. Separate families with no boundary profile from those containing a specified boundary profile S_i; reversal and complementation handle L_i.",
    "why": "Put c=5−i, m=p+2i, d=q+2c+1, r=c+1. Compatibility with S_i forces at most i omissions on the left m coordinates and at most r inclusions on the right d. A union violation is possible only when both right traces have size r and are disjoint, and the left omission sets are also disjoint. Thus at each left omission rank k, the top-right-rank pairs form an intersecting subfamily of the product of the k- and r-uniform layers. The direct-product Erdős–Ko–Rado bound gives density at most max(k/m,r/d), since m≥2k and d≥2r.",
    "compute": "For each pinned case use U_i=S(m,i)S(d,c)+binom(d,r) Σ_{k=0}^i binom(m,k)max(k/m,r/d); discard it if floor(U_i)≤P, using exact arithmetic. Apply the logged M≥2000 cutoff and weight filter, then run integer conflict-clique covers or exact branching on surviving pinned and no-boundary cases. For any clique exceeding P, output its weighted profiles and independently verify every profile pair, including self-pairs, against the prefix criterion before claiming a counterexample."
  }
}
