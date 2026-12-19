{
  "action": "team",
  "reason": "Start with three complementary tests: look for a small obstruction without assuming its shape, test a mechanism that could force one, and search for incompatible patches beyond the small-graph range.",
  "hypothesis": {
    "idea": "Low-degree vertices may force more color distinctions than four colors permit, either directly or when two triangular patches are glued together.",
    "why": "At degree two or three, the neighborhood must be rainbow. These are exact pairwise inequalities. At higher degree, only three distinct neighbor colors are needed, so a search must not impose properness or require the whole neighborhood to be rainbow.",
    "compute": "1. Enumerate small plane triangulations and delete each inequivalent vertex. This covers near-triangulations with simple outer boundary, since adding a vertex adjacent to the whole boundary reverses the construction. Test the exact neighborhood constraints. 2. In wheels, triangulated strips, and variants with boundary ears, form the graph joining pairs that share a degree-two or degree-three neighbor. Test whether this forced-inequality graph needs five colors. 3. Enumerate triangular patches, recording boundary colors and the set of neighbor colors seen at each boundary vertex in every coloring valid at interior vertices. Glue patches with matching boundary colors, union the seen-color sets, and check the seam vertices at their final degrees. For any failure, retain the plane embedding and an independently reproducible exact zero-count certificate."
  }
}
