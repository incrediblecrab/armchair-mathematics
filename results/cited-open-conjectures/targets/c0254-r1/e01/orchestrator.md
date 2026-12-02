{
  "action": "swarm",
  "reason": "A graph with no exact 2-bisection may still admit imbalance 2. Start with known bisection obstructions, but test which fragments can force imbalance at least 4 after every allowed color swap.",
  "hypothesis": {
    "idea": "Join rooted fragments by bridges, starting with fragments obtained by subdividing one edge of the Petersen graph or another small cubic graph. Test both a central vertex with three branches and asymmetric trees of branches.",
    "why": "The condition on monochromatic components is equivalent to each vertex having at most one neighbor of its own color. A bridge therefore couples the color choices of its two fragments in a way that can be tracked exactly.",
    "compute": "For each rooted fragment, tabulate every attainable triple (root color, number of same-color internal neighbors at the root, |B|-|W|) among locally valid colorings. Merge across bridges, adding signed imbalances and rejecting joins that give either endpoint a second same-color neighbor. Seek a finished cubic graph whose spectrum misses -2, 0, and 2; verify any hit independently from its explicit edge list."
  }
}
