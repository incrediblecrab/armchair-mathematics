{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction, p. 3 (unnumbered conjecture): “Finally, let us note that counter-examples given in [6] disprove the conjecture that if G is a bridgeless cubic graph with k(G) ≤ 4, then P12 ≺ G. It was presented in [8], and P12 stands for the unique cubic graph obtained from the Petersen graph by expanding one of its vertices into a triangle (see Figure 6).”",
  "reason": "The extraction preserves the §1 conventions “finite, undirected graphs”, “They do not contain loops” and “graphs may contain parallel edges”, as well as the definition of k(G) as “the smallest number of perfect matchings that are needed to cover E(G)”. The §1 condition “f (∂G (w)) = ∂H (z)” is exactly a local bijection because both stars have three edges. The witness has 18 degree-three vertices and 27 distinct loopless edges; each listed matching pairs all 18 vertices, and across the four matchings IDs 0, 5, 7, 11, 12, 14, 17, 22 and 25 occur twice while every other ID occurs once. Thus every edge is covered but also omitted by some matching, whose complement consists of cycles, so no edge is a bridge. The reported UNSAT result therefore refutes the historical conjecture, but the quoted §1 passage already credits [6] with its disproof without identifying this particular graph.",
  "check_next": "Replay the 18-vertex certificate independently of the enumeration through order 14: allow all six permutations of each of the 12 target stars and verify that every surviving branch ends in contradiction. Compare the graph up to isomorphism with the examples in [6] before claiming novelty for this witness."
}
