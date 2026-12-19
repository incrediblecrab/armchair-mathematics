{
  "action": "deepen",
  "reason": "The previous searches used particular spanning trees. With few branch vertices, the strongest possible leaf bound can be computed exactly, making it practical to search mixed branching patterns rather than another prescribed hub family.",
  "hypothesis": {
    "idea": "Every connected graph other than a path satisfies Q ≤ L−2, where L is the maximum number of leaves in a spanning tree. Since L−2 ≤ n−2rad, every counterexample to the paper must violate this stronger inequality first.",
    "why": "Let H be the vertices of degree at least three. For each U ⊆ H, weight each edge by its number of endpoints in U, take a maximum-weight spanning tree, and subtract 2|U| from its weight. The maximum over U is exactly L−2: for any fixed tree T, the best U consists of its branch vertices, and the resulting score is the sum of d_T(v)−2 over those vertices, which equals its leaf count minus two.",
    "compute": "Enumerate connected kernels with at most six branch vertices in increasing order of kernel size, allowing leaves, loops, and parallel links. Expand links using the reduced lengths from the log, retaining only simple nonpaths and deduplicating. Compute Q by edge-degree counts and L−2 by at most 64 weighted spanning-tree calls per graph. For every Q>L−2 survivor, compute rad by all-source BFS and test Q>n−2rad exactly. Report an edge list, eccentricities, and an exact radical comparison for any actual violation; failure of the stronger leaf bound alone does not count."
  }
}
