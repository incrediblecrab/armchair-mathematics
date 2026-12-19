{
  "action": "deepen",
  "reason": "A four-edge cut tests a joint constraint that the path and tripod experiments did not settle. It also permits an exact search without enumerating independent sets of the entire glued graph.",
  "hypothesis": {
    "idea": "Two individually feasible patches may have incompatible selection laws on four terminals. Delete the endpoints of one edge from each of two triangle-free cubic plane graphs, then join the four exposed neighbors on each side by a noncrossing matching.",
    "why": "Each patch inherits feasible 3/8 marginals from its parent, but the glued graph needs a coupling in which no matched terminals are both selected. Separate overlap bounds do not guarantee such a coupling. The matching preserves planarity, cubicity, and triangle-freeness.",
    "compute": "Use the L=8,12,16 tight rings and the 21 previously tested cubic polyhedral parents. Test all edge-deletion orbits, patch pairs including repeated patches, and inequivalent noncrossing matchings. Project each patch's exact 3/8-marginal distributions onto its 16 terminal masks. Test for a joint table with those projected marginals, allowing only mask pairs that avoid every matching edge. If infeasible, retain the glued edge list and extract nonnegative integer weights w. Certify 8α_w<3w(V) by tabulating each patch's maximum weight at each exact mask and maximizing the sum over compatible pairs."
  }
}
