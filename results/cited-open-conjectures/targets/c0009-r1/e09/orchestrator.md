{
  "action": "deepen",
  "reason": "At (10,3), both outer vertices can be eliminated exactly. This reduces the K22 search to two cases on the ordered middle K20 without assuming saturation or mirror symmetry.",
  "hypothesis": {
    "idea": "Search triangle-free blue colorings of vertices 1,…,20 with no reflective red P10. Let D_k be the set of starting vertices of direct red P_k traversals (their minima), and F_k the starting vertices of reflected traversals (their maxima). If edge 0–21 is blue, the exact extension criterion is that F_9 and D_9 are disjoint red cliques. If it is red, the criterion is that F_8 and D_8 are red cliques; overlap is allowed.",
    "why": "To block paths using just one outer vertex, 0 must be blue to F_9 and 21 blue to D_9. With a blue outer edge, no red P10 uses both ends, and disjointness prevents a blue triangle through both. With a red outer edge, a path using both starts 0,21 or 21,0, forcing 21 blue to D_8 and 0 blue to F_8. These also cover D_9 and F_9 by truncation. In either case the forced neighborhoods suffice: color all other outer-to-middle edges red.",
    "compute": "Encode the two criteria separately using interval path flags. For a SAT model, reconstruct K22 and independently count both red P10 orientations and blue triangles; three zeros refute the formula. If both cases are UNSAT, check both proofs to establish the upper bound 22, matching the reported lower bound."
  }
}
