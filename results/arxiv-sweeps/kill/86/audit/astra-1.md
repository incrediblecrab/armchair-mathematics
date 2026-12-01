{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction, p. 3 (unnumbered conjecture): “Finally, let us note that counter-examples given in [6] disprove the conjecture that if G is a bridgeless cubic graph with k(G) ≤ 4, then P12 ≺ G. It was presented in [8], and P12 stands for the unique cubic graph obtained from the Petersen graph by expanding one of its vertices into a triangle (see Figure 6).”",
  "reason": "The extraction preserves the conventions of §1 (“finite, undirected graphs”; “They do not contain loops”; “graphs may contain parallel edges”), its definition that “k(G) is the smallest number of perfect matchings that are needed to cover E(G)”, and its condition “f (∂G (w)) = ∂H (z)”, which is exactly a bijection on each three-edge star. The edge list gives a connected loopless graph of degree three at every vertex; each matching uses vertices 0–17 exactly once, and their union covers all 27 edge IDs, with only 0, 5, 7, 11, 12, 14, 17, 22 and 25 covered twice. Every edge is omitted by some listed matching and therefore lies on a cycle in that matching’s 2-regular complement, so none is a bridge. Given the reported noncolorability, the witness refutes the original implication, but the quoted passage already credits [6] with its disproof without identifying this particular graph. The 18-vertex witness is outside the search’s stated enumeration through 14 vertices; that discrepancy concerns its provenance, not its eligibility.",
  "check_next": "Replay the certificate with the specified P12 edge numbering, verifying that every surviving label is branched on and every leaf is contradictory. Trace the order-18 input separately and compare it up to isomorphism with the examples in [6] before claiming novelty for this graph."
}
