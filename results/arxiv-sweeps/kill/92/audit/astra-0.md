{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 1.1 ([3]). Every bridgeless cubic graph admits a 2-bisection, except for the Petersen graph.",
  "reason": "Section 2 (Preliminaries) specifies “finite and simple” and “every vertex is of degree three”, without requiring connectedness; the §1 (Introduction) condition “every monochromatic component has at most two vertices and the color classes have equal size” is equivalent on simple graphs to the extracted coloring rule. Vertices 0–3 form K₄, and the cycle (4,5,8,10,6) is matched in order to (7,9,12,13,11), whose cycle edges take steps of two: this is a Petersen component. All 14 vertices have three distinct neighbors and all 21 edges lie on cycles, so the union is simple, cubic and bridgeless; “except for the Petersen graph” (Conjecture 1.1) does not exclude this union. K₄ must split 2–2 to avoid a monochromatic triangle, leaving five vertices of each color on Petersen. Up to rotation and color exchange, the first cycle must read BBWBW, forcing the matched inner vertices at positions 0 and 1 to be white. The third inner white cannot occupy position 3, where it sees both forced whites, or position 2 or 4, where it sees one forced white and its white outer neighbor.",
  "check_next": "Check Ban and Linial [3] for a standing connectedness convention or an explicit discussion of disconnected unions before claiming historical novelty. This witness refutes the printed wording, not the connected-graph formulation."
}
