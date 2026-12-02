{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the searches so far leave gaps even at small orders. An exhaustive search through 20 vertices can either find a smallest-order counterexample or certify that any counterexample needs at least 21 vertices.",
  "hypothesis": {
    "idea": "For every n ≤ 20 and every feasible maximum degree Δ, the breadth-first complete tree C minimizes the distance spectral radius.",
    "why": "Enumerating by order rather than by family covers simultaneous changes in degree sequence, depth, and leaf placement. The largest order in this range has 823,065 unlabeled trees before screening.",
    "compute": "Enumerate all unlabeled trees in increasing order for n = 2,…,20, checking each order's count against A000055 before grouping by exact maximum degree. Skip only trees isomorphic to their C. Discard T when its edge-cut lower bound exceeds an exact upper bound for ρ(C). For every survivor, refine rational bounds from Dᵏ1; use characteristic-polynomial root isolation if the bounds do not separate, so equality is not mistaken for failure. At the first strict reversal, report n, Δ, the edge list of T, and an exact certificate that ρ(T) < ρ(C). Otherwise report the largest fully certified order."
  }
}
