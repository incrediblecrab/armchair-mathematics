{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1. [6] Let G be a bridgeless cubic graph. Then ω(G) ≤ 2r(G).",
  "reason": "The extraction respects §2’s convention “we only consider simple graphs (no parallel edges or loops)”, §2’s resistance definition “the minimum number of edges whose deletion makes G 3-edge-colourable”, and §1’s oddness definition “the minimum number of odd components in any 2-factor of G”. The edge list gives a simple cubic graph with 6 + 9·8 = 78 vertices and 117 edges. Every edge within an arm lies on a cycle, including the paired links between blocks; contracting the three arms leaves K₃,₃, so none of the hub edges is a bridge either. Deleting (3,10), (4,34), and (5,58) leaves the displayed proper three-colouring, and each of the three disjoint Petersen-minus-a-vertex subgraphs requires a deletion, giving r(G) = 3. The reported oddness therefore refutes Conjecture 1: 8 > 2·3. The resistance-three disproof, though not necessarily this particular graph, is explicitly recorded in §1: “We disproved Conjecture 1 in [1], where bridgeless cubic graphs of resistance three, weak oddness four, and arbitrarily large oddness are constructed.”",
  "check_next": "To certify oddness 8, enumerate all perfect matchings and verify that their complementary 2-factors have at least eight odd cycles, with equality attained. Compare the arm construction with [1] before claiming that this exact 78-vertex graph was published there."
}
