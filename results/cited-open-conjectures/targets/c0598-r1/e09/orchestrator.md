{
  "action": "deepen",
  "reason": "Audit the four hard k=7 masks before scaling to k=8. Solver agreement checks the clauses, not the crucial implication that every genuine robber win satisfies them.",
  "hypothesis": {
    "idea": "Masks 31, 55, 62 and 63 can be excluded while representing a robber pass as equality, without assuming that two outside vertices with the same seed neighborhood are interchangeable.",
    "why": "Fix the seed H and optionally name one actual outside vertex u. Restrict cops to H or H+u. Record the robber as a named vertex or by its neighborhood in the named set. Every real winning state then has a winning reply to every named cop move: a pass preserves the actual vertex; a move to a distinct vertex supplies an edge in an induced P7-free diagram. The abstraction may admit extra replies, but must retain these.",
    "compute": "Rebuild the four masks independently. Use shared variables for realized outside neighborhood types. For each realized anchor type, require the original state and all four shifted states to survive in its anchored game. Allow passes explicitly, keep distinct same-type moves separate, and never require a cop move to an unnamed vertex. Document how a fixed winning host satisfies each clause family. Generate constraints on demand and check an UNSAT proof per mask; report any surviving abstract model as an audit gap, not a counterexample."
  }
}
