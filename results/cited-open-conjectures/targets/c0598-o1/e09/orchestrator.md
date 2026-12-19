{
  "action": "deepen",
  "reason": "The rim-only search failed for a specific reason: two exterior vertices dominated its apparent survivor. The trace method from epoch 8 can turn that failure into a search rule: when evasion requires an exterior vertex, add it as a legal cop position. This tests a structural case without restricting the graph to triple disjointness.",
  "hypothesis": {
    "idea": "Every finite connected P₆-free graph with a dominating induced C₆ has cop number at most three.",
    "why": "Start with the rim as a seed S. If three cops win on S even against an overapproximation of the robber that omits certain exterior neighborhood types, then every counterexample extending S must realize at least one omitted type. Branching on those types gives the cops new positions without assuming that vertices of the same type are twins.",
    "compute": "Represent each seed vertex exactly and each exterior vertex by its neighborhood in S, which must meet the rim. Keep types for which adding one vertex preserves P₆-freeness; allow a move between exterior types if two adjacent representatives preserve P₆-freeness with S. Include passes. Compute the three-cop fixed point with cops restricted to S. An empty initial fiber prunes every completion. Otherwise, if three cops win on S itself, start with all exterior types omitted and restore them greedily while preserving a cop win. Branch by adjoining one representative of each still-omitted type, up to seed symmetry, and recompute. If a seed itself defeats three cops, report its adjacency list, exhaustive induced-P₆ count, and unrestricted three-cop fixed-point certificate. Budget cutoffs are unresolved branches, not exclusions."
  }
}
