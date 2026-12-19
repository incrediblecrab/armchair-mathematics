{
  "action": "deepen",
  "reason": "No counterexample is known from these tests. All 187 pair-surviving k=8 seeds admit one-round completions, so the useful distinction is whether a forced reply can survive later cop moves. The anchored-type test that closed the last four k=7 seeds addresses that question.",
  "hypothesis": {
    "idea": "Some unresolved k=8 seeds can be excluded by naming one forced robber reply and tracking all subsequent moves by cops restricted to named vertices.",
    "why": "Restricting five cops to named vertices helps the robber. Allowing transitions between unnamed neighborhood types whenever an edge is possible in a P₈-free extension also helps the robber. A loss even under both relaxations rules out every host represented by that branch.",
    "compute": "Deduplicate masks 267 and 571 against the unresolved ledger. For each remaining seed, choose a required move with no safe named reply and the fewest feasible fresh types. Branch on each type by naming its witness. Compute the robber fixed point over named vertices and feasible unnamed types, allowing passes and repeated cop positions. Close the seed only if every branch loses at least one required state; save the move and induced-path certificates. Treat a surviving abstract state as unresolved, not as a counterexample."
  }
}
