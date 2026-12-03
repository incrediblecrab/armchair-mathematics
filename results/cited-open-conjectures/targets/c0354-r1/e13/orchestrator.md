{
  "action": "deepen",
  "reason": "At (21,2,2), the best product has 297,992 sets. The neighboring ordered splits each have 294,996, so a hybrid needs to recover only 2,997 sets beyond either runner-up. The competing-product-first cover settled (19,2,2) and gives an exact fallback if no hybrid wins.",
  "hypothesis": {
    "idea": "Outsiders from the 8+12 and 12+8 splits may be jointly compatible while displacing many of the same sets from the optimal 10+10 product. Each split leaves one coordinate free.",
    "why": "For a compatible outsider collection S, its exact gain over the optimal product A is w(S)−w(N_A(S)), where N_A(S) is the union of conflicting anchor profiles. A positive gain of even one suffices; no estimate of the unrestricted maximum is needed.",
    "compute": "Take A to require at least 6 of the first 10 and at most 4 of the last 10. Start with outsiders from the two runner-ups. Maximize gain by a closure min-cut ignoring outsider conflicts; if its maximizing set contains a conflicting pair, branch by excluding one endpoint or the other. Prune at gain ≤0. If this pool fails, run the unrestricted anchored cover with runner-up outsiders first. Return explicit profile IDs, expanded cardinality, and exact pairwise intersection and omission minima for any gain; claim equality only if a verified cover costs 2·386²=297992."
  }
}
