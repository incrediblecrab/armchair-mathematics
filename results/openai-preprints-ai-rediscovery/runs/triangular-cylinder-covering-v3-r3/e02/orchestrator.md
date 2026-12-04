{
  "action": "deepen",
  "reason": "The regular tetrahedron has three distinct sharp covers by opposite edge pairs, but no five edge directions can violate the bound. An exact six-direction search can test whether pieces of those sharp covers can be recombined more cheaply.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search for a cover of the regular tetrahedron using all six edge axes and bases made of closed triangles in barycentric coordinates.",
    "why": "Projection along edge ij is encoded by the two remaining barycentric coordinates x,y. Their triangle x,y ≥ 0, x+y ≤ 1 is affinely equivalent to the full shadow, of area A = minShadowArea(K). Cutting at x=k/n, y=k/n and x+y=k/n gives tiles of area A/n². For even n the known sharp covers use exactly n²/2 tiles, so a saving of one tile disproves P.",
    "compute": "For n=2,4,6,8, pull all six tile grids back to the tetrahedron. For each full-dimensional arrangement cell, require selection of at least one of its six projected tiles. Enumerate incidences with rational arithmetic and solve the LP relaxation first. Where its optimum is below n²/2, search for a binary cover using at most n²/2−1 tiles; do not impose symmetry on the selection. Verify any witness by exact cell incidences: closed tiles cover the cell closures and hence every boundary point. If the LP is sharp, extract rational dual cell weights to identify what prevents a saving at that resolution."
  }
}
