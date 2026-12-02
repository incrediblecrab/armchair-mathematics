{
  "action": "deepen",
  "reason": "Density alone cannot settle KG(7,2). On the seven pairs forming a cycle, give consecutive cells weights (54,1,54,1,54,18,18)/200. The minimum weighted degree is 91/200 > 4/9 and the density is 12817/20000 > 16/27, so even the 4-color density test misses it. Yet an explicit three-partition certifies that it passes.",
  "hypothesis": {
    "idea": "Every surviving KG(7,2) weighting either passes the density test or admits a three-partition whose missing cross edges compensate for its internal edges.",
    "why": "Let M be the total weight of unordered internal edges and X that of unordered cross nonedges, weighting pair ij by w_i w_j. The PSD Gram correction Z_ij = 1[same part] − 1/3 gives P(w) ≤ 4/9 + (2/3)(7M−X). Thus X ≥ 7M suffices without a proper coloring. In the cycle example, parts {2,3,4}, {5,6}, {7,1} give M=1/40000 and X=432/40000.",
    "compute": "Enumerate surviving supports up to point relabeling and impose the occupied-degree constraints. Where density is insufficient, search for partitions minimizing 7M−X. Certify whole rational simplices at once: for the symmetric quadratic form Q representing 7M−X, it suffices that uᵀQv ≤ 0 for every pair of simplex vertices, including u=v. Subdivide uncovered regions and test their weights directly for positive spectral excess; a failed partition test is not a counterexample."
  }
}
