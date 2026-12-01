{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1. [6] Let G be a bridgeless cubic graph. Then ω(G) ≤ 2r(G).",
  "reason": "The extraction matches §2’s convention “we only consider simple graphs (no parallel edges or loops)”, §1’s oddness definition “the minimum number of odd components in any 2-factor of G”, and §2’s resistance definition “the minimum number of edges whose deletion makes G 3-edge-colourable”. The edge list has 6 + 9·8 = 78 vertices, each of degree three, and 117 distinct nonloop edges. Within each arm, the chorded 8-cycles and their paired attachments leave no bridge; contracting each arm to a vertex leaves K₃,₃, so no edge between an arm and the rest is a bridge either. The supplied colouring omits just (3,10), (4,34), and (5,58), and each of the three disjoint Petersen-minus-a-vertex subgraphs requires a deletion, giving r(G) = 3. The reported ω(G) = 8 therefore violates the bound: 8 > 2·3. The resistance-three disproof is already known, independently of whether this exact graph appeared before: §1 states, “We disproved Conjecture 1 in [1], where bridgeless cubic graphs of resistance three, weak oddness four, and arbitrarily large oddness are constructed.”",
  "check_next": "To verify the reported oddness, enumerate all perfect matchings and count odd cycles in their complements: none should have fewer than eight, and at least one should have exactly eight. Compare the graph with the construction in [1] to settle its exact provenance."
}
