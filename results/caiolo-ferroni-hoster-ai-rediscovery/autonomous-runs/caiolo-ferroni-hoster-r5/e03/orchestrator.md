{
  "action": "deepen",
  "reason": "The bicircular and Dowling tests varied multiplicities or group order. Signed graphs allow a different experiment: hold the graph fixed and change which overlapping cycles are balanced. This changes flat incidences without adding elements, and a spanning-tree normalization makes the search exhaustive for each graph.",
  "hypothesis": {
    "idea": "Some signing of a connected cubic graph on 10 or 12 vertices gives a frame matroid whose gamma polynomial has a nonreal pair.",
    "why": "A sign change toggles the balance of every cycle containing that edge. Balanced cycles are circuits, while an unbalanced cycle is independent. The unbalanced signings of a fixed connected graph all have the same matroid rank, so failures can be sought by varying dependencies at fixed rank and size.",
    "compute": "Start with the Petersen graph, pentagonal prism, and 10-vertex Möbius ladder, then extend to other connected simple cubic graphs on 10 and 12 vertices. Orient each edge uv and use the column e_u−s_uv e_v over F_3. Set tree-edge signs to +1 by vertex switching; enumerate all 64 or 128 remaining signings per graph, respectively, modulo automorphisms if useful. Enumerate flats by column closure and screen each square-free gamma polynomial by exact Sturm count. For any failure, publish the signed edge list and recompute H* using the defining Möbius-kernel recurrence. Certify the failure by comparing the number of distinct nonpositive roots with the degree of the square-free part of H*, not the degree of H*."
  }
}
