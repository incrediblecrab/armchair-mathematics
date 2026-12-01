{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction, p. 3 (unnumbered conjecture): “Finally, let us note that counter-examples given in [6] disprove the conjecture that if G is a bridgeless cubic graph with k(G) ≤ 4, then P12 ≺ G. It was presented in [8], and P12 stands for the unique cubic graph obtained from the Petersen graph by expanding one of its vertices into a triangle (see Figure 6).”",
  "reason": "The extraction preserves §1’s conventions: “finite, undirected graphs” that “do not contain loops” but “may contain parallel edges”, with k(G) defined as “the smallest number of perfect matchings that are needed to cover E(G)”. The §1 requirement “for each vertex w ∈ V (G) there is a vertex z ∈ V (H), such that f (∂G (w)) = ∂H (z)” is exactly a local bijection because both stars have three edges. The 27 listed edges form a loopless cubic graph on 18 vertices; each nine-edge matching meets every vertex once, and their union covers edge IDs 0–26. Only edge 0 is common to the first two matchings, and the third omits it, so every edge lies in some matching’s complement, a union of cycles; hence none is a bridge. Given the reported noncolorability, the witness refutes the conjecture, but §1’s words “counter-examples given in [6] disprove the conjecture” establish that the disproof was already known, not that this particular graph appeared in [6].",
  "check_next": "Replay the noncolorability certificate on the listed 18-vertex graph with the specified P12 edge numbering; the reported enumeration through order 14 does not cover this witness. Compare the graph up to isomorphism with the examples in [6] before claiming the witness itself is new."
}
