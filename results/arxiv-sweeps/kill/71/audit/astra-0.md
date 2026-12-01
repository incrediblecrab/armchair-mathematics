{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1. [6] Let G be a bridgeless cubic graph. Then ω(G) ≤ 2r(G).",
  "reason": "The extraction matches §2’s “we only consider simple graphs (no parallel edges or loops)” and “minimum number of edges whose deletion makes G 3-edge-colourable”, and §1’s “minimum number of odd components in any 2-factor of G”. The edge list gives 78 vertices, 117 distinct loopless edges, and degree three at every vertex. Each chord lies on a cycle, and contracting the nine disjoint 8-cycles leaves a subdivision of K₃,₃ with some edges doubled, so no edge is a bridge. Deleting (3,10), (4,34), and (5,58) gives the supplied proper colouring; conversely, the three listed vertex sets induce disjoint copies of the Petersen graph minus a vertex, each requiring an internal edge deletion. Thus r(G) = 3, and the reported ω(G) = 8 violates the bound because 8 > 6. This resistance-three disproof is already known: §1, after Conjecture 2, states “We disproved Conjecture 1 in [1], where bridgeless cubic graphs of resistance three, weak oddness four, and arbitrarily large oddness are constructed.”",
  "check_next": "To certify ω(G) = 8, enumerate perfect matchings and count odd cycles in their complements: at least one complement must attain eight, and none may have fewer. Compare the graph with [1] up to isomorphism before claiming that this exact 78-vertex witness was published."
}
