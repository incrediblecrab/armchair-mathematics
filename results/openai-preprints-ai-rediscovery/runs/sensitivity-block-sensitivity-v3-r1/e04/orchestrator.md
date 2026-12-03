{
  "action": "deepen",
  "reason": "The distance-11 pair orbit on 33 coordinates is 11 disjoint triangles. Its maximum matching has size only 11, so the 15-disjoint-pair obstruction does not apply. Yet a sensitivity-4 completion would suffice for ¬P.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Partition the coordinates into 11 triples. Pin zero and all singletons false, and all 33 within-triple pairs true. Determine whether these pins extend to a table of sensitivity at most 4.",
    "why": "Give each pinned pair weight 1/2. Every coordinate has load exactly 1, but the total weight is 33/2 > 4². The fractional amplification reduction would turn a completion into an unbounded ratio.",
    "compute": "Average over triple and within-triple permutations without assuming the table is invariant. Start with the 364 vertex types indexed by counts of triples of weights 0,1,2,3. Impose edge-incidence budgets separately at each color, then strengthen with joint color distributions on overlapping stars that forbid five opposite neighbors. Extract an exact infeasibility certificate if possible. If the relaxation survives, use its tight constraints to guide completion search; only a verified full table counts as a seed."
  }
}
