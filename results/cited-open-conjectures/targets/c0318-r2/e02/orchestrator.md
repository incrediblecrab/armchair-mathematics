{
  "action": "deepen",
  "reason": "The earlier matchings rule out triple-based outsider pools. A matching can also bound an unrestricted pool, and when the bound is positive it identifies a specific set to test.",
  "hypothesis": {
    "idea": "A profitable ear-star exchange may use outsiders whose pairs intersect in different chords, with no common ear or prescribed triple.",
    "why": "Fix an ear star S. For any outsider pool R, join each outsider to the members of S chord-disjoint from it. If the maximum matching has size ν, Hall’s theorem gives max_{X⊆R} (|X|−|N_S(X)|) = |R|−ν. This is an exact upper bound on the gain before requiring X to be pairwise intersecting.",
    "compute": "Start at n=10 with R all outsiders, prioritizing pools compatible with a pair of triangulations sharing a chord but no ear. Prune a pool if its matching saturates R. Otherwise extract a maximum-deficiency set X by alternating paths. If X contains a chord-disjoint pair u,v, branch on R without u and R without v: every intersecting subset survives in at least one branch. If X is intersecting, output its chord lists and independently enumerate N_S(X); verify every pair in X shares a chord and that |X|+429−|N_S(X)|>429. Distinguish exhausted branches from timeouts."
  }
}
