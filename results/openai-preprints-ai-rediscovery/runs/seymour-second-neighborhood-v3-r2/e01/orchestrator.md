{
  "action": "team",
  "reason": "The statement is Seymour’s second-neighborhood conjecture. No argument yet warrants a blueprint. Pursue three independent lines: vertex deletion, weighted blow-ups, and exact counterexample search.",
  "direction": null,
  "hypothesis": {
    "idea": "In a smallest counterexample, every vertex z has a predecessor v whose first neighborhood exceeds its second by exactly one and whose second neighborhood is unchanged by deleting z.",
    "why": "Deleting z produces a witness v by minimality. Deletion cannot enlarge v’s second neighborhood, so it must remove a first neighbor. That reduces the first count by exactly one, forcing both the original gap of one and preservation of the entire second neighborhood.",
    "compute": "First, prove the deletion lemma in Lean and test whether its predecessor constraints contradict one another. Independently, for small oriented base graphs solve (A−B)x ≥ 1, x ≥ 1 over the rationals, where A is adjacency and B is exact distance two; scaling a feasible x gives integer clone counts for a counterexample. In parallel, search by increasing vertex count with SAT, encoding second-neighbor membership as an equivalence so multiple paths count only once. Check any candidate against the original Lean definitions."
  }
}
