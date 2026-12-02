{
  "action": "deepen",
  "reason": "At the first unresolved prime, p=17, a counterexample must contain at least 6 coplanar points. Enumerating its full intersection with that plane before searching in three dimensions gives an exhaustive search with a stronger pruning rule.",
  "hypothesis": {
    "idea": "Test whether any admissible planar core at p=17 extends to 17 nonplanar points with at most 17 directions.",
    "why": "Choose a richest line with k points; the triple reduction gives k≥3. If r planes through the line contain other points, each contributes at least k nonaxial directions, disjoint across planes. Thus rk≤16. The richest such plane contains m≥k+ceil((17−k)/r) points. It determines at least k+1 directions, and one outside point gives m more, so m≤16−k. Together these leave only (k,m)=(3,6…13), (4,8…12), or (5,9…11).",
    "compute": "Normalize the line to the x-axis, the richest plane to z=0, one planar point to e2 and one outside point to e3. Enumerate the k-point axis sets up to affine equivalence and planar cores T in the stated ranges, pruning when |D(T)|+m>17. Identify T with its xy-coordinates: an outside candidate (a,z), z≠0, contributes exactly the slopes (a−T)/z to T, while e3 already contributes −T. Discard candidates whose union exceeds the budget, then backtrack outside the plane, counting mutual differences too. Report survivor counts per axis set; certify any witness with an affine basis and the direction histogram of all 136 pairs."
  }
}
