{
  "action": "deepen",
  "reason": "The fourteen positive relaxations at m=4 are the clearest unresolved lead. None of the tested satellite rules won, but those rules do not exhaust the pairwise-compatible additions. An exact pivot search can distinguish a genuine gain from one that depends on incompatible omissions.",
  "hypothesis": {
    "idea": "For at least one of the fourteen targets, a compatible collection of additions outside the pivot star outweighs the star members it forces out.",
    "why": "Omissions with the same nonempty witness signature T(X) have identical compatibility and can be selected as a whole class. For any compatible collection of outside classes, the optimal repair is exact: delete precisely the inside classes whose signatures are disjoint from at least one selected signature.",
    "compute": "Process the fourteen targets in descending relaxed gain. Use all translates and weight each signature by its exact omission count. Compute a maximum-weight closure by min-cut: each outside class earns its weight and forces deletion of every disjoint inside class at its weight. Prune if the gain is nonpositive. If a positive optimizer contains two disjoint outside signatures, branch on forbidding either one; every compatible solution survives in at least one branch. For the first compatible positive optimizer, extract maximal omissions, give a covering shift for every pair including self-pairs, and independently count their downset to verify it exceeds 2^|D|. Claim a target is ruled out only if the search included every nonempty signature."
  }
}
