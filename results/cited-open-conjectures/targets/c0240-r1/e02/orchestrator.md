{
  "action": "deepen",
  "reason": "Test exactly when a family covered by two witness stars can beat one star. This includes every compatible family having a member with exactly two witnesses, with no bound on its generators. A single failed matching yields an explicit counterexample.",
  "hypothesis": {
    "idea": "Some noninterval B has two distinct translates U=B and V=B+h for which the bipartite graph of incompatible choices has a Hall deficiency.",
    "why": "Put K=U∪V and s=|V∖U|. Inside K the left choices are all sets containing U but not V, and the right choices contain V but not U. Each side has 2^s−1 vertices. Join opposite choices when their intersection contains no translate of B. Within each side every pair is compatible, and K is compatible with both. This core reduction is exact: for each outside mask Z, pair the left slice with outside mask Z with the right slice having its complement. Their intersections lie entirely in K. Summing the resulting core bounds covers every set once; conversely, any compatible core family lifts with arbitrary outside bits.",
    "compute": "Enumerate affine-inequivalent (B,h) first for n≤18, then larger moduli with s≤8. Skip cores containing no third translate, whose conflict graph is complete bipartite. Compute a maximum matching on each remaining core. If it is not perfect, extract a Hall set H on the left and its neighborhood N(H). Take H, every right vertex outside N(H), and K, then allow arbitrary outside bits. Report n, B, h, H, the witnessing shifts for retained cross-pairs, and the exact size (2^s+|H|−|N(H)|)·2^(n−|K|)>2^(n−|B|). A perfect matching instead certifies the star bound for that pair."
  }
}
