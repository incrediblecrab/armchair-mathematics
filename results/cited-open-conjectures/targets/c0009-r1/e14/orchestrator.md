{
  "action": "deepen",
  "reason": "The K49 seed has only two obstructing vertex sets. Count red-to-blue changes, not total flips: one new blue edge may require many blue-to-red repairs to destroy the cycles it creates. This permits unrestricted repairs beyond the clique-interface family.",
  "hypothesis": {
    "idea": "At (a,b)=(12,5), a small number of new blue edges in the K49 seed, together with arbitrary deletions of original blue edges, suffices to avoid both targets.",
    "why": "With exactly two additions, each disjoint red K12 must receive one edge that breaks both path orientations. In sorted ranks these are precisely the six pairs (i,11−i), for i=0,…,5. Thus 36 addition pairs exhaust this budget, without restricting deletions.",
    "compute": "First independently verify the seed counts (2,2,0). For each of the 36 pairs, keep both additions blue. Branch on deleting an original blue edge from a surviving blue C5; prune immediately if a red path appears, since further deletions cannot destroy it. If all pairs fail, use incremental SAT with an increasing bound only on original red edges turned blue; do not retain the opposite-rank restriction at higher budgets. For any hit, output the seed-relative flip list and independently certify zero red paths in each orientation and Σ_{i<j} B[i,j](B⁴)[i,j]=0."
  }
}
