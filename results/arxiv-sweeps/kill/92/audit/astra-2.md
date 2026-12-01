{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 1.1 ([3]). Every bridgeless cubic graph admits a 2-bisection, except for the Petersen graph.\nSection 1 (Introduction): “A 2-bisection is a vertex 2-coloring in which every monochromatic component has at most two vertices and the color classes have equal size.”\nSection 2 (Preliminaries): “All graphs in this paper are finite and simple. A graph is cubic if every vertex is of degree three.”",
  "reason": "As printed, there is no connectedness hypothesis: having no bridge does not require connectedness, and the monochromatic component bound is equivalent to having at most one same-color neighbor per vertex. Vertices 0–3 form K4, while vertices 4–13 form the Petersen graph: the 5-cycle (4,5,8,10,6) has respective spoke partners (7,9,12,13,11), joined at cyclic distance two. The union has 14 vertices of degree three and 21 distinct edges, all on cycles, so it is simple, cubic, bridgeless, and not itself Petersen. The neighbor bound forces K4 to split 2–2, so a global 7–7 split would force the Petersen component to admit the impossible 5–5 2-bisection. Conjecture 1.1 names only “the Petersen graph,” not this disconnected union.",
  "check_next": "Check the original wording and standing conventions in Ban and Linial [3] before attributing this refutation to them. A connectedness or 2-edge-connectivity requirement there would exclude the witness despite the literal wording quoted here."
}
