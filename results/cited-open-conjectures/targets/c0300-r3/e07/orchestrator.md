{
  "action": "deepen",
  "reason": "Order 32 is the first unresolved tight order. Every nonadjacent pair extends to a maximum independent set there, but that does not imply the maximum sets can be balanced. It suffices to test edge-maximal hosts: adding a legal edge preserves tightness by the independence theorem, and a coloring of the supergraph colors the original.",
  "hypothesis": {
    "idea": "A connected edge-maximal triangle-free subcubic planar graph on 32 vertices with independence number 12 may have no distribution on its 12-sets giving every vertex marginal 3/8.",
    "why": "At marginal 3/8 the expected set size is 12, so only 12-sets can receive positive probability. A quick obstruction is six vertices T meeting every 12-set in at most two vertices: with w=4+1_T, every independent set weighs at most 50, while 3w(V)=402>400.",
    "compute": "Reconstruct candidates by deleting a minimum-degree vertex and its neighbors. Degree at most one is impossible by the independence bound; degree two leaves 29 vertices and degree three leaves 28, in both cases with independence number exactly 11. Include disconnected residuals; in the cubic case their total degree deficit from three is exactly six. After legal reconstruction and isomorphism reduction, test the six-mark obstruction, then solve the full rational balance LP on surviving hosts. For any failure, return the graph and integer weights verifying 8 max_I w(I)<3w(V) over all independent sets; failure to find an eight-set coloring alone does not count."
  }
}
