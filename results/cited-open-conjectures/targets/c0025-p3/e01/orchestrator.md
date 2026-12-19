{
  "action": "swarm",
  "reason": "It suffices to test maximal point stabilizers: if H ≤ M < G, every derangement on G/M is also a derangement on G/H. Every proper subgroup of a simple group is core-free, so a hit gives a faithful transitive action.",
  "hypothesis": {
    "idea": "Search maximal-subgroup coset actions in parallel: sporadic and small Lie-type groups via character tables, classical groups via invariant-subspace tests, and alternating groups via cycle types.",
    "why": "The best candidates are subgroups meeting conjugacy classes of large total size, not necessarily subgroups of smallest index. Exact class coverage tests this directly.",
    "compute": "For each pair (G,M), determine the G-classes meeting M using a verified subgroup class fusion or equivalent membership criterion. Sum the sizes of the missed classes to get D. Test 325D < 89|G| by integer arithmetic; retain G, M, and the missed class list for verification. Distinguish equality from a counterexample."
  }
}
