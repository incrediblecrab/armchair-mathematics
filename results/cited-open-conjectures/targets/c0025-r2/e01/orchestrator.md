{
  "action": "swarm",
  "reason": "It suffices to test maximal point stabilizers: if H ≤ M < G, every derangement on G/M is also a derangement on G/H. This reduces the search to primitive actions without losing a counterexample.",
  "hypothesis": {
    "idea": "Search sporadic and small Lie-type groups using character tables, alternating groups using maximal-subgroup cycle types, and classical families using exact fixed-point counts. In parallel, identify the action attaining 89/325 and test its neighboring parameters.",
    "why": "The table search covers exceptional actions, while varying the parameters of a tight example may reveal a smaller proportion beyond the tabulated range.",
    "compute": "For each maximal subgroup M, identify exactly which G-conjugacy classes meet M, using a verified class fusion or the coset permutation character. Sum the sizes of the missed classes to obtain D. Flag only strict inequalities 325D < 89|G|, retaining G, M, and the missed class sizes as the certificate."
  }
}
