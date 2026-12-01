{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 1.1 ([3]). Every bridgeless cubic graph admits a 2-bisection, except for the Petersen graph.",
  "reason": "Section 2 states “All graphs in this paper are finite and simple”; neither that convention nor Conjecture 1.1 requires connectedness. The definition before Conjecture 1.1 requires that “every monochromatic component has at most two vertices and the color classes have equal size”, exactly global balance with at most one same-color neighbor per vertex. Vertices 0–3 form K4, and vertices 4–13 form Petersen: in order, their two-subset labels are 12, 34, 35, 45, 15, 25, 24, 14, 23, 13. The union is simple, every vertex has degree three, every edge lies on a cycle, and its 14 vertices distinguish it from Petersen. K4 must split 2–2 to avoid a monochromatic triangle, so a global 7–7 split would force an impossible 2-bisection of Petersen. Conjecture 1.1 excludes “the Petersen graph”, not every graph with a Petersen component; the supplied paper does not record this union.",
  "check_next": "Check Ban and Linial [3] for a connectedness convention before attributing this refutation to their original formulation. The witness refutes the statement as printed here, not its connected-graph version."
}
