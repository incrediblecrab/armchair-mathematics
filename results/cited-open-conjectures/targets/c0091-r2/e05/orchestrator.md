{
  "action": "deepen",
  "reason": "The K5 search tested four-port gadgets in one wiring pattern with a prescribed five-colour witness. Joining two gadgets directly across four edges removes both restrictions. The existing census supplies every connected four-port gadget through order 16, so this search reaches order 32 without enumerating cubic graphs of that order.",
  "hypothesis": {
    "idea": "Two four-port gadgets can have incompatible boundary states at four colours but compatible states with a larger palette.",
    "why": "Record the colours at both ends of each crossing edge, up to simultaneous colour renaming. A colouring extends across the join exactly when the two gadgets admit a common state after reversing the edge ends on one side. Thus an empty intersection rules out every four-colouring, not just recolourings of a planted witness.",
    "compute": "Enumerate gadgets by deleting the ends of a marked edge from census graphs through order 18, retaining connected remainders with four distinct degree-two ports. This is exhaustive through order 16: any such gadget can be capped by two adjacent new vertices, each attached to two ports. Discard gadgets containing `FFqbG`. Compute exact four-colour boundary relations, enforcing the neighbour rule at each port using its proposed exterior colour. Group identical relations and test all port bijections by bitset intersection. For empty intersections yielding order at least 20, test the corresponding joins first at five colours and then, if needed, at |V|. Return an adjacency list, a checked upper witness, and the two reproducible disjoint four-colour relations for any hit."
  }
}
