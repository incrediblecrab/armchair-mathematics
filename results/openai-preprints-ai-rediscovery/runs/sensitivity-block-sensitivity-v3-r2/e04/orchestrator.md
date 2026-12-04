{
  "action": "extremes",
  "reason": "Target the first unresolved ordinary-sensitivity case: can sensitivity 3 coexist with ten disjoint sensitive blocks? Minimal triple blocks exhaust the sensitivity budget at their endpoints, forcing labels that a sparse search can exploit without assuming the function is symmetric.",
  "direction": "bound",
  "hypothesis": {
    "idea": "After normalizing the base to zero and shrinking the ten blocks, split by their sizes in {1,2,3}, with at most three singletons. Seek a small contradiction for each size profile.",
    "why": "For a minimal triple A, its accepting endpoint has three rejecting deletion neighbors, so every outside one-bit extension is accepting. Each deletion neighbor already has one sensitive edge and can have at most two accepting outside extensions. Thus, except in at most six outside directions, the translated triple again has an accepting endpoint with three rejecting deletion neighbors. This rule can be iterated wherever that local pattern occurs.",
    "compute": "Seed a sparse cube-label SAT instance with the minimal-block labels. Expand translated triples and vertices with several nearly completed rows, enforcing sensitivity at most three on exposed edges. Use row permutations only to reuse isomorphic instances, never to equate labels. Replay UNSAT cores in Lean; treat a partial SAT labeling as inconclusive unless extended to the full cube."
  }
}
