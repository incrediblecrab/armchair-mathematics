{
  "action": "deepen",
  "reason": "The Four Color Theorem gives a certificate for every Hamiltonian sphere triangulation. On an even Hamilton cycle, select alternate edges. On an odd one, select two consecutive edges that do not share a face, then match the remaining path. Such a turn exists: otherwise the chords joining each vertex’s two cycle neighbors would have to alternate inside and outside an odd cycle. In both cases the selected edges cover every vertex and no two share a face.",
  "hypothesis": {
    "idea": "Extend this edge-cover certificate to disks and marked triangular cores. For each selected interior edge uv, delete uv and join the opposite corners x,y of its two faces. The replacements preserve planarity because their face pairs are disjoint. Both u and v now have three original neighbors forming a triangle in the auxiliary graph, so any proper four-coloring of that graph meets their demands.",
    "why": "One cover certifies every face-insertion mask: discard the flips touching selected faces. Each vertex not on a selected face keeps its covering flip; each selected face stays rainbow, so giving its center the missing fourth color satisfies its corners. Avoiding the three edges of a marked outer triangle also preserves its rainbow boundary.",
    "compute": "Test order-16 irreducible triangular cores first, then disks surviving the known reductions. Search for interior edges covering every degree-at-least-three vertex, with at most one per face; protect the edge between each degree-two vertex’s neighbors. For marked cores forbid the three outer edges. When no cover exists, test the actual graphs and masks by unrestricted exact deficit minimization. A failed cover is not a counterexample."
  }
}
