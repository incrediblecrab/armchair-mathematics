{
  "action": "deepen",
  "reason": "The five-port census bounded cap order, and its extension proof covered only ordinary rungs. Bounding the number of open edges instead lets one test arbitrarily long sequences of other moves. A completed search at one width would rule out a whole family, not just another graph order.",
  "hypothesis": {
    "idea": "A narrow nonbipartite graph may lose its last four-colour boundary state when two open edges are joined to a new vertex and a different port is branched, while an unrestricted colouring survives.",
    "why": "For each ordered frontier, keep the partition of open edges by their inside endpoint, one unrestricted colouring pattern on both ends of those edges, and the exact table of four-colour patterns. For identical endpoint partitions and unrestricted patterns, a smaller four-table dominates a larger one: every continuation that separates the palettes for the larger table also does so for the smaller. This permits sound pruning without an order cutoff.",
    "compute": "Start with one vertex and three open edges. Add a vertex by consuming k=1, 2 or 3 edges from distinct inside endpoints and opening 3-k new ones. Require proper incident edges and exactly two neighbour colours at the new vertex. Update the four-table exactly; for the unrestricted witness, enumerate ways to reuse frontier colours or introduce fresh ones, modulo relabelling. Saturate frontier width 5 first, then 6 if feasible. A hit is an empty frontier with a surviving unrestricted witness and an empty four-table. Retain predecessors, reconstruct the graph and colouring, and independently certify four-colour impossibility by exhaustive canonical colour branching. If no hit appears, distinguish a saturated width from a budget-limited search."
  }
}
