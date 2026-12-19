{
  "action": "deepen",
  "reason": "Rank eight and hive dimension three are the smallest unexcluded rank and dimension in which the degree alone can refute the conjecture. In three displacement coordinates, an exact search need not bound partition sizes or triangulate the full Horn cone.",
  "hypothesis": {
    "idea": "A Horn-strict rank-eight boundary has a three-dimensional hive polytope with exactly three integer hives. Search only gap patterns admitting a nonunimodular vertex basis: if every basis is unimodular in the saturated displacement lattice, any fiber with an integer anchor has integral vertices, and dimension three forces at least four.",
    "why": "For each remaining pattern, the rhombus slack forms cut displacement space into sign cones. Their Hilbert bases give a finite set of moves connecting every integer fiber: a displacement decomposes into moves with no slack-sign cancellation, so every partial sum stays feasible. A fiber therefore has exactly three points precisely when it contains a connected triple with no feasible move from that triple to a fourth point.",
    "compute": "For each surviving pattern, enumerate pairs of distinct moves u,v from a common anchor h; every connected triple has such a center. Solve for an integral anchor and Horn-strict boundary making h,h+u,h+v feasible and blocking every move from each to a point outside the triple. For a solution, report the partitions, independently enumerate all base hives, and exhibit four affinely independent rational feasible hives. If the search is exhausted, record the patterns excluded without extrapolating to higher dimensions."
  }
}
