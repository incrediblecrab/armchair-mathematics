{
  "action": "swarm",
  "reason": "Start with three complementary tests: look for a short obstruction forced by low-degree vertices, search small graphs for obstructions involving higher degrees, and test whether gluing individually colorable pieces creates incompatible boundary requirements.",
  "hypothesis": {
    "idea": "A near-triangulation may force five vertices to have pairwise distinct colors, or two pieces may admit no compatible coloring after gluing.",
    "why": "Every degree-2 or degree-3 vertex forces all its neighbors to have distinct colors. These forced inequalities give a cheap obstruction test, but gluing can change degrees, so constraints must be recomputed on the final graph.",
    "compute": "Search triangulated disks, maximal outerplanar graphs, and examples with cut vertices or bridges. Build the graph of forced inequalities and test for a K5. Independently, enumerate vertex partitions into at most four color classes, without requiring properness, and count those for which every open neighborhood meets at least min(deg(v),3) classes. For any zero count, return the graph, its plane embedding, and either the ten witnessed K5 inequalities or a reproducible exact enumeration."
  }
}
