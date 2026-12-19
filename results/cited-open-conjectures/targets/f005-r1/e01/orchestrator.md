{
  "action": "extremes",
  "reason": "Eight vertices is the first possible failure. If two tetrahedra share a vertex v, its link is normal and flag, so the flag Hirsch theorem gives a path between them of length at most |V(lk(v))| − 3 ≤ n − 4. Thus violating endpoints must be disjoint, and we can fix them as 0123 and 4567.",
  "hypothesis": {
    "idea": "Search first for an 8-vertex complex that blocks every four-step path from 0123 to 4567, then extend to n = 9 if n = 8 is infeasible.",
    "why": "At n = 8 every four-step path must exchange one vertex of 0123 for one of 4567 at each step. There are exactly (4!)² = 576 such paths, so the distance obstruction can be encoded exactly without guessing the dual graph.",
    "compute": "Use one Boolean per tetrahedron. Select both endpoints and forbid selecting all three intermediate tetrahedra of each of the 576 paths. Derive faces from selected facets. In each vertex-link graph require every triangle to be a link face and forbid K4; together these conditions are exactly flagness for a 2-dimensional link. Enforce normality by connectivity cuts for disconnected face stars, including the empty face. For n = 9 require all vertices to occur and replace the path clauses by integer facet labels with endpoint values 0 and 6 differing by at most one across selected dual edges. For any solution, independently output the facets, a minimal nonface of size at least three, and exact endpoint BFS layers; recheck every face star and vertex link from the facet list."
  }
}
