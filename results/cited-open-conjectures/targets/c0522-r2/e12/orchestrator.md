{
  "action": "team",
  "reason": "Split the remaining (24,6) search by matching deficiency rather than by the sizes of one planted pair. This gives three exhaustive cases. In particular, a deficient 11-set forces a constraint on its entire 13-vertex complement, while absence of such an 11-set forces every bad half to have a known structure.",
  "hypothesis": {
    "idea": "Search for a connected counterexample with minimum degree at least 14 in three cases: a deficient 11-set, multiple structured bad halves, or no bad halves.",
    "why": "If an 11-set U has matching number at most 4, every half U+v is unmatchable. Extendability forces every 12-subset of its 13-vertex complement to be unmatchable, so that complement has matching number at most 5. Otherwise, for every unmatchable half S, both S and every S−v have matching number 5. By Gallai–Edmonds, every component of S is factor-critical; deficiency two means exactly two components. Internal minimum degree at least 2 leaves only 3+9 and 5+7.",
    "compute": "Worker 1: enumerate paired Tutte barriers certifying deficiency at least 3 on both the 11- and 13-vertex sides, pruning whenever a vertex needs more than nine nonneighbors. Worker 2: with no deficient 11-set, plant two distinct noncomplementary bad halves (the unique-pair case was excluded). Enumerate the 4-by-4 intersection tables of their two shore partitions and enforce both sets of missing edges before branching on edge witnesses. Worker 3: with all halves matchable, use the exact singleton test: for an 11-set U let D(U)={y in U : P(U−y)>0}; an edge xy with x outside U is forced on U+x exactly when N(x) intersects D(U) in {y}. Require such a witness for every edge. Verify any survivor by the full complementary-half and edge-deletion counts."
  }
}
