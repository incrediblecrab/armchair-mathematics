[
  {
    "idea": "Search fullerenes for a cluster of pentagons that no independent set can nearly saturate.",
    "why": "A fullerene has twelve pentagonal faces. Give each vertex weight equal to the number of pentagons containing it. The total weight is 60, and each pentagon contributes at most two to an independent set. If every independent set misses at least two of these 24 available slots, its weight is at most 22. The known 11/4 upper bound forces it to be at least 22 at optimum, so the exact target is A=22 and D=4.",
    "compute": "Generate fullerenes of orders 26 through 40 with buckygen. On the subgraph induced by the pentagon vertices, test by exact maximum-weight independent set (MWIS) whether score 23 is attainable. If the maximum is 23, also optimize nonnegative rational face weights λ summing to one: maximize over λ the minimum over independent sets I of Σ_F λ_F(2−|I∩F|).",
    "progress_signal": "An optimized loss strictly above 1/8 certifies a violation: set w(v)=Σ_{F containing v}λ_F and clear denominators. Save the graph, weights and exact MWIS certificate. Conversely, one independent set meeting all twelve pentagons twice rules out every weighting of this form on that graph."
  },
  {
    "idea": "Look for a planar two-sheeted cover of a nonplanar fractional obstruction that retains the obstruction on its vertex fibers.",
    "why": "There is a concrete starting point: the planar generalized Petersen graph P(14,2) covers P(7,2) by reducing indices modulo seven. The base violates 8/3, but a cover need not. The sheet swap makes the search exact and small: averaging any separating weight with its swap preserves total weight and cannot increase its MWIS.",
    "compute": "For the two order-14 exceptions, the two order-19 exceptions and F22 from the second paper, fix a spanning tree. Lift tree edges within sheets; independently lift each remaining edge straight or crossed. This takes at most 4096 signings per base. Filter for connected, nonbipartite planar lifts. For each survivor maximize 2Σ_i w_i with w_i≥0, imposing Σ_i w_i|I∩fiber(i)|≤1 for every independent set I by exact MWIS separation.",
    "progress_signal": "An objective above 8/3 gives the signing and rational fiber weights; scale to integers and verify 3W>8A on the lift, not the base. Exact optima at most 8/3 for every surviving signing exclude these entire cover families, not just symmetric guesses for the weights."
  },
  {
    "idea": "Start with a planar strip that provably violates the bound at degree four, then test whether splitting its degree-four vertices preserves a weighted violation.",
    "why": "Use m cells (a_i,b_i,c_i) with edges a_i b_i,a_i c_i and links b_i a_{i+1},c_i b_{i+1},c_i c_{i+1}; omit c_m. This planar triangle-free strip has 3m−1 vertices and independence number exactly m: taking two vertices in a cell forces the next cell empty, the last cell cannot supply two, and all a_i can be taken. Its unit-weight excess 3n−8α=m−3 is exactly the number of degree-four vertices requiring repair.",
    "compute": "For m=9 and 12, replace each degree-four c_i by an edge or a two-edge path, assigning two old incidences to each endpoint. Try all 36 period-two rules: each parity chooses a path length and one of three pairings of (a_i,c_{i−1},b_{i+1},c_{i+1}). Keep only planar triangle-free outputs. Compute the best minimum marginal by rational unit flow through consecutive compatible cell masks: every source-to-sink path represents an independent set.",
    "progress_signal": "A best marginal below 3/8 is decisive only on the repaired strip. Extract integer dual vertex weights and certify A by the same cell-mask recurrence. A flow attaining 3/8 gives an exact exclusion for that parameter and split rule; the degree-four strip itself is not a counterexample."
  }
]
