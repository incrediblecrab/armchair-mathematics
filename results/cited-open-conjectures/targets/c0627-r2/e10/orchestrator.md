{
  "action": "deepen",
  "reason": "The twelve-point B=1 case admits a screen independent of which point is the anchor. Removing nine equal copies leaves 76 terms. If this residual sequence has any zero sum of length divisible by 9 but not by 27, decompose it into minimal zero sums after tagging by 1 in C₉. Each part has length at most D(C₉⁶)=49, so at least one has length 9, 18, 36, or 45. Every case succeeds using the reserved nine and the established block reductions.",
  "hypothesis": {
    "idea": "Screen the 76-term residual sequence up to affine equivalence before choosing where to restore the nine copies.",
    "why": "Write its twelve multiplicities as c_i≤8, allowing zero at the former anchor. The deficits d_i=8−c_i total 20. Delete a point maximizing floor(d_i/3). On the eleven-point core, the tripling caps floor(c_i/3) differ from all twos by at most five units in total, or at most four if the deleted cap is zero. This reuses the eleven-point affine classes from epoch 9.",
    "compute": "For each core and admissible cap pattern, seek a ternary zero sum of length 3, 6, or 12; tripling gives a lift-independent witness. On misses, test all 243 possible deleted columns together: for added count a=1 or 2 within its cap, a core count vector of the required remaining length and syndrome v rules out column −v/a. Include lower-rank cores. For survivors, expand exact multiplicities and restore nine copies at each admissible anchor. In the lift search, also test whether 4 or 13 residual terms sum to the residual total: their complements have length 72 or 63 and trigger the same reduction. Report a counterexample only with explicit columns, multiplicities, and an exhaustive zero coefficient at length 45."
  }
}
