{
  "action": "deepen",
  "reason": "Search (4,9) on 28 vertices without fixing the parent. Deleting the two leftmost vertices gives an exact extension test: for each avoiding 26-vertex suffix, restoring both vertices reduces to at most 27 small 2-SAT instances.",
  "hypothesis": {
    "idea": "Set edge 12 blue without loss: no ordered AP₉ uses an edge between its two smallest vertices. This also excludes every red MC₄ using both 1 and 2. On the suffix, let Hₘ be the possible largest vertices of blue alternating paths on m vertices starting at the right extreme.",
    "why": "An AP₉ using just one new vertex u exists exactly when u has a blue edge to H₈. One using both starts 1,i,2,j and continues from j along a right-starting six-vertex path. Thus it exists exactly when 1i, 2i and 2j are blue for some j∈H₆ with j<i.",
    "compute": "Search unrestricted suffixes symbolically using the interval recurrence for H₆ and H₈. Force both new rows red to H₈. Branch on the least p∈H₆ blue-adjacent to 2, or none, enforcing that choice. For finite p require 1i or 2i red for every i>p. For each increasing red two-edge suffix path a-b-c and each u∈{1,2}, require ua or uc blue. These clauses are necessary and sufficient. Verify any model by exact copy counts; if UNSAT, certify coverage of all suffixes and p branches."
  }
}
