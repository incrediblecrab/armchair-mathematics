{
  "action": "deepen",
  "reason": "At (15,6), four interchangeable blocks are the next untested symmetry class. A symmetric-chain decomposition gives a finite list of forced configurations even for balanced block sizes, where perimeter peeling stalls.",
  "hypothesis": {
    "idea": "Every residual four-block grid at (15,6) obeys the unweighted rank-D bound unless its selected profiles shatter a probe of size D+1.",
    "why": "Pair the four blocks and partition each pair-grid into symmetric chains. Two such chains form a rectangle of capacities u,v whose reference rank is (u+v−3)/2. If |u−v|≥3, that rank already has maximum width. If the capacities are k,k+1, the reference rank has k profiles and the width is k+1. Thus strict excess forces saturation of at least one such rectangle. It has only k+2 maximum antichains: each uses every short-axis coordinate and the long-axis coordinates in decreasing order, omitting one value.",
    "compute": "Test the distinct positive residual capacities m_i−2s_i from four-block partitions of 15 with max m_i≤6, using D=6−Σs_i. Choose the pairing with the fewest saturation roots and branch over its forced antichains. Prune when the remaining poset cannot reach rank-D size plus one. If a candidate shatters p, branch on its missing trace t by forbidding the entire box t≤f≤t+capacity−p. Exhaustion certifies the four-block exclusion via the binomial expansion. A residual witness alone is not a counterexample: test its parent weighted grid and require at least 5,006 sets, incomparability, and an explicit missing trace for every seven-probe profile."
  }
}
