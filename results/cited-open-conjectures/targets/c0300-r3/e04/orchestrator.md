{
  "action": "deepen",
  "reason": "A planar piece with two attachment vertices can force a fractional obstruction even when the piece itself is fractionally colorable. Two short path extensions test this exactly using one joint probability, without requiring the graph to attain the independence bound.",
  "hypothesis": {
    "idea": "Find a triangle-free planar subcubic graph H with distinct, nonadjacent, cofacial vertices x,y of degree at most two. Among independent-set distributions with every marginal exactly 3/8, let [L,U] be the attainable range of t = P(x,y both selected). Seek U < 1/8 or L > 1/4.",
    "why": "Marginals can be thinned to exactly 3/8. Adding a path of length two between x and y requires its new vertex to be selected only when both terminals are absent, an event of probability 1/4+t; hence t must be at least 1/8. Adding a path of length three requires its two adjacent new vertices to occupy disjoint events of total probability 3/4, neither available when both terminals are selected; hence t must be at most 1/4. Either strict violation gives a planar triangle-free subcubic counterexample to the conjectured extension.",
    "compute": "Prioritize pieces with only x,y of degree two and all other vertices cubic: generate them by subdividing two distinct cofacial edges of small planar cubic multigraphs, retaining simple triangle-free results and deduplicating marked pairs. Solve both endpoint LPs exactly; if H itself is infeasible, test H directly. For a strict hit, output the obstructed graph's edge list and integer vertex weights w, and compute alpha_w exactly to verify 8 alpha_w < 3 w(V). Endpoint equality is not a hit."
  }
}
