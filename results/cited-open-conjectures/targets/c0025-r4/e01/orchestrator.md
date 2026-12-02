{
  "action": "swarm",
  "reason": "It suffices to search maximal point stabilizers: enlarging a proper stabilizer can only decrease the derangement proportion. This gives independent searches a common exact test.",
  "hypothesis": {
    "idea": "Search sporadic and small Lie-type groups using character tables, classical groups using subspace and form stabilizers, and alternating groups using cycle types.",
    "why": "A counterexample requires a maximal subgroup meeting conjugacy classes of total proportion greater than 236/325. Prioritize subgroup families near this threshold rather than groups of large order alone.",
    "compute": "For each explicit pair (G,H), use a verified class fusion or an exact membership criterion to identify every G-class disjoint from H. Sum their sizes to obtain D, the number of derangements on G/H, and test 325D < 89|G|. Retain the missed classes and their sizes as the certificate."
  }
}
