{
  "action": "deepen",
  "reason": "At k=6, order 23 is the first order not covered by the reported exclusion. Fixing the robber’s entire component gives a sound way to prune partial graphs before enumerating all exterior edges.",
  "hypothesis": {
    "idea": "No 23-vertex P6-free graph has a component R outside the closed neighborhood of a maximum-degree vertex v in which the robber can evade two roaming cops while a third cop stays at v.",
    "why": "The parked cop prevents safe escape from R. Once R is fixed as an entire component of G−N[v], adding neighbors of v or edges among those neighbors can give the roaming cops more moves but gives the confined robber none. A two-roamer win using only forced edges therefore excludes every completion of that branch.",
    "compute": "Replay the order-22 exclusion as a control, then enumerate order 23 across all feasible maximum degrees and residual sizes, allowing additional exterior components. For each fixed R, test partial sets of neighbors of v with their forced edges; record each winning subset as a pruning certificate. On every completed survivor, exhaust induced P6 extensions and solve the unrestricted three-cop game. Save labeled adjacency and a placement-covering closed evasion relation for any counterexample, or replayable branch counts for an exclusion."
  }
}
