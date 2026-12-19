{
  "action": "deepen",
  "reason": "At degree 16, a center of type (3,2,2) links two shell tests: it pairs two (3,2) rows and simultaneously covers three (2,2,2) rows. Exploiting that link gives exact pruning conditions for the full length-three shell without freezing either successful four-cycle patch.",
  "hypothesis": {
    "idea": "The two pinned shells cannot simultaneously satisfy the matching constraints on (3,2) rows and the divisibility constraints on (2,2,2) rows.",
    "why": "Fix an oriented 3-cycle a. Its 78 rows a·e are indexed by edges e on the other 13 labels. After accounting for centers of types (5), (4,2), and (3,3), the remaining edges must pair perfectly: pairing disjoint e and f selects the center a·e·f. That choice also covers exactly the three triple matchings {e,f,d} with d an edge of the support of a. After these hits and the (4,2) hits, the remaining triple matchings must partition into groups of four, each group consisting of all three-edge subsets of one four-edge matching.",
    "compute": "Run both second-pin branches with shared center variables and distance conflicts, leaving the four-cycle choices free. Enforce perfect-matching feasibility in each 3-cycle layer. For every fixed j-edge matching, j=0,1,2, impose that the number of residual triple matchings containing it is divisible by 4−j: each selected four-edge matching containing it contributes exactly 4−j rows. Use these cuts before branching on the four-edge matchings. Require a checkable contradiction to exclude a branch; a feasible shell is not a tiling."
  }
}
