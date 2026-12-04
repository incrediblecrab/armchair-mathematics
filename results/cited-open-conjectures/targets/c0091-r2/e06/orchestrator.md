{
  "action": "deepen",
  "reason": "Order 20 is the first unresolved order, and its complete census has only 510,489 graphs. Testing it directly covers graphs with no useful cut or gadget decomposition. If it yields no counterexample, the same search can continue at order 22.",
  "hypothesis": {
    "idea": "A cubic graph at order 20 or 22 admits a 2-homogeneous colouring but none with four colours.",
    "why": "Every four-colour rejection at order 18 contains `FFqbG`, which rules out every palette. The informative cases are therefore four-colour rejections without that subgraph; none of the family exclusions settles those cases at order 20.",
    "compute": "Enumerate nonisomorphic connected simple cubic graphs, checking census totals of 510,489 at order 20 and 7,319,447 at order 22. Skip a graph only with a verified `FFqbG` subgraph embedding or a checked four-colour witness. For each remaining graph, solve exactly: require unequal colours on every edge and exactly one true pairwise equality among each vertex's three neighbours. On four-colour UNSAT, try five colours, then |V| if five fails. For any separation, retain the graph6 string, an explicit upper colouring, and an independently checked four-colour UNSAT certificate. Claim an order exclusion only after accounting for its full census."
  }
}
