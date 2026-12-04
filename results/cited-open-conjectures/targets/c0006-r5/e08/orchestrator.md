{
  "action": "deepen",
  "reason": "At (3,13), all 200 unresolved eleven-class graphs have exactly 171 red edges. Equality in the deletion bound forces constraints on the vertex order that can be tested before counting any paths.",
  "hypothesis": {
    "idea": "Track each red edge through the 11 blue-edge deletion rounds. Its interval can only shrink, and the 171 original red edges must finish bijectively on the pairs of the 19-vertex core at positions 7 through 25.",
    "why": "In a column round removing the leftmost vertex v, if vj is red, equality requires a blue edge ij with v<i<j to be deleted. Transfer the red label from vj to ij; use the mirror rule in row rounds. Core endpoints never move. Thus the first seven and last six vertices must each be blue cliques. For every core vertex x, its red neighbours in the first six need distinct earlier blue core neighbours of x; its red neighbours in the last five need distinct later ones. No blue core pair can serve two demands.",
    "compute": "Enumerate the two exterior sets modulo twins. Build core orders by subset DP, admitting each vertex only if both neighbour-count inequalities hold. For surviving orders, test simultaneous demand assignment by bipartite matching, then search the exterior orders and run the exact AP recurrence. Matching is only a necessary test: report a counterexample only with an explicit 30-vertex word and exact zero counts for red triangles and blue AP_13."
  }
}
