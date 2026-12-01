{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered, Burr and Rosta [5]): “Erdős [10] conjectured that every complete graph is common, and Burr and Rosta [5] extended this conjecture to all graphs.” The domain is “a fixed non-empty graph H” (§1); “All graphs are finite, simple, and undirected” (§2). §2.1: “Consequently, H is common if and only if m(H, W) ≥ 2^{1−e(H)} for every graphon W.”",
  "reason": "The five distinct edges form a triangle with two leaves at vertex 0, and the block matrix defines a symmetric measurable graphon. The extracted expectation is exactly §2.1’s “m(H, W) = t(H, W) + t(H, 1 − W)”; symmetry everywhere rather than almost everywhere does not change the densities. In red, all five vertices must occupy one block, giving (9/10)^5/16; in blue, the triangle contributes ((1/10)^3 + 3/10)/4, and each leaf independently contributes 11/20 conditional on vertex 0’s block. The sum is (59049 + 36421)/1600000 = 9547/160000 < 1/16 = 2^(1−5). The disproof is old, but the witness is not one of the cases identified in §1: “Sidorenko [26] showed that a triangle with a pendant edge is not common” names a four-vertex graph, and “every graph containing K4 is not common” does not cover this K4-free graph.",
  "check_next": "Before claiming novelty for this particular graph, check [26] and [14] for a broader result covering a triangle with two pendant edges at the same vertex. Merely containing the known four-vertex example is not enough."
}
