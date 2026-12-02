{
  "action": "deepen",
  "reason": "The splice lemma handles two-edge cuts with a 3-edge-colorable side. A ring joined by two edges at each interface instead has four edges leaving each block. It can combine untested snark fragments, and exact boundary relations can test mixed rings without solving each graph from scratch.",
  "hypothesis": {
    "idea": "Four-terminal fragments may each be colorable but impose incompatible constraints when arranged in a ring. Start with the Petersen graph and both Blanuša snarks; obtain fragments by deleting two adjacent vertices or cutting two independent edges. Retain four distinct terminal roots and try every ordered split into two input and two output ports.",
    "why": "For each pendant stub, record its color and the set of induced colors on the other edges at its root. Two stubs can be identified exactly when their colors agree and their recorded sets are disjoint: the only new distance-two conflicts are between edges at opposite ends of the join. Distinct terminal roots ensure the joins form a matching.",
    "compute": "Enumerate each fragment's feasible input/output relation using the full (1²,2⁴) constraints. Compose relations with the join test, keeping color names consistent across both ports. Search mixed rings through 70 vertices, deduplicating identical products. A ring fails exactly when no feasible output is compatible with its initial input. For any failure, emit the simple cubic graph's edge list and independently produce a checkable UNSAT certificate from its line graph."
  }
}
