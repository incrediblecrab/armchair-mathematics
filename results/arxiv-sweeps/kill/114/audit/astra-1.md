{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered): “Erdős [10] conjectured that every complete graph is common, and Burr and Rosta [5] extended this conjecture to all graphs.” §1 fixes a “non-empty graph H”; §2 states: “All graphs are finite, simple, and undirected.” §2.1: “m(H, W) = t(H, W) + t(H, 1 − W).” “Consequently, H is common if and only if m(H, W) ≥ 2^{1−e(H)} for every graphon W.”",
  "reason": "The edge list gives a simple five-edge graph: triangle 012 with leaves 3 and 4 both attached to 0, and the block matrix defines a symmetric measurable graphon. Section 2 requires symmetry “for almost every (x, y) ∈ [0, 1]²”; choosing an everywhere-symmetric representative does not change the extracted expectation. Red contributes (9/10)^5/16 because all five vertices must lie in the same block. For blue, the triangle lies in one block with probability 1/4 and splits with probability 3/4, while each leaf independently contributes 11/20 conditional on vertex 0’s block. Thus the total is (9/10)^5/16 + ((1/10)^3/4 + (3/4)(1/10))(11/20)^2 = 9547/160000 < 1/16 = 2^(1−5). Section 1 says “Sidorenko [26] showed that a triangle with a pendant edge is not common” and that “every graph containing K₄ is not common”; the disproof is old, but neither result as quoted covers this two-leaf, K₄-free witness.",
  "check_next": "Before claiming novelty for this particular graph, check [26] and [14] for a broader result covering an odd cycle with multiple pendant edges; the strict numerical refutation itself does not depend on novelty."
}
