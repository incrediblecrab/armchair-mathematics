{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the array audit was incomplete. A census of primitive permutation actions targets realized graphs outside the bipartite and antipodal searches. It can detect distance-regular graphs even when the chosen group is not distance-transitive.",
  "hypothesis": {
    "idea": "Test whether a union of undirected orbitals in a primitive almost-simple action of degree 257–4095 realizes an untested counterexample.",
    "why": "Primitivity makes every nonempty orbital graph connected. Adding edges cannot increase diameter, so any orbital union of diameter below five rules out all its supersets. This prunes the search without losing a possible witness.",
    "compute": "Use the GAP primitive-group catalogue, keeping actions of rank at least six. Pair each orbital with its transpose and enumerate unions with diameter pruning. Compute BFS shells on the point-stabilizer orbit quotient. Test whether the backward and forward neighbor counts are constant on each shell; by vertex transitivity this certifies distance-regularity globally. For each new array, isolate the second-largest eigenvalue of its intersection matrix and compare every eligible interior score with both endpoints by exact algebraic signs. For a strict win, report the catalogue group ID, orbital representatives, array and exact score certificate."
  }
}
