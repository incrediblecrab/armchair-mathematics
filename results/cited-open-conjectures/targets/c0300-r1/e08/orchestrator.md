{
  "action": "deepen",
  "reason": "The searches favor the conjecture, but they leave a distinct compatibility test: a port law that works across one three-edge cut need not work at all six edges of a tetrahedron simultaneously.",
  "hypothesis": {
    "idea": "Take four copies of a planar patch with three distinct cofacial ports of degree at most two. Properly edge-color K₄ with colors 1, 2, 3. For each edge of color i, join port i of its two patches. The resulting graph is planar, triangle-free, and subcubic if the patch is.",
    "why": "At most one copy can select all three ports in an independent set: any two such copies conflict on their joining edge. Thus a patch whose 3/8-marginal laws all select the full triple with probability greater than 1/4 would give a counterexample. Even if this quick test passes, the other port patterns can still be incompatible.",
    "compute": "Start with patches obtained by deleting one vertex from sharp cubic census graphs; its neighbors are the ports. Enumerate the compatible quadruples of port masks (at most 8⁴ before filtering). Test whether a convex combination of their normalized mask histograms equals the port law of a patch distribution covering every vertex with probability at least 3/8. This LP is exact: color-preserving symmetries of K₄ act transitively on its four vertices, and patch interiors can be sampled conditionally on their masks. For any failure, output the explicit graph and integer weights, then independently maximize the independent-set weight A over the compatible quadruples and verify 8A < 3W."
  }
}
