{
  "action": "team",
  "reason": "P is Seymour’s second-neighborhood conjecture. Start with three independent attacks: vertex deletion, weighted duality, and exact counterexample search.",
  "direction": null,
  "hypothesis": {
    "idea": "In a smallest counterexample, every vertex x has a predecessor v whose first neighborhood exceeds its second by exactly one and whose second neighbors all remain reachable after deleting x.",
    "why": "A witness v in G−x loses at most one first neighbor and cannot gain a second neighbor by deletion. Thus v must lose exactly one first neighbor, namely x, and no second neighbors. Choosing such a predecessor for every x forces a directed cycle of these constrained arcs.",
    "compute": "Team 1: analyze simultaneous deletion of vertices on that cycle, tracking second neighbors that lose all intermediates. Team 2: for adjacency and exact-distance-two matrices A and B, seek a nonzero p ≥ 0 with (B−A)ᵀp ≥ 0; this rules out every positive vertex weighting with (A−B)w > 0. Team 3: search small oriented base graphs for such a strict weighting by exact LP. A positive rational solution scales to integer clone counts, giving a concrete counterexample to check in Lean."
  }
}
