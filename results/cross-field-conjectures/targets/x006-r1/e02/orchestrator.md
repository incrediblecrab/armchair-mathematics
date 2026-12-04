{
  "action": "deepen",
  "reason": "The positive certificates depend on restricted sign patterns or a single final arrival. An exact search with unrestricted signs and magnitudes tests whether several prefixes can jointly rule out every allocation.",
  "hypothesis": {
    "idea": "Search for a three-agent matrix by learning one necessary constraint from each surviving recipient map, without guessing a trap structure.",
    "why": "For a fixed map, row, and prefix, failure is a conjunction of linear inequalities in the utilities. Thus searching over rational matrices need not impose a magnitude cutoff.",
    "compute": "Start with n=3, m=8. Given a candidate matrix, enumerate passing row masks and find a partition. If one exists, let a be its recipient map and add this cut to an exact rational linear-arithmetic solver: for some i,t, D >= 1 and D - n*s_j*u_i(g_j) >= 1 for every j <= t, where D = u_i(G_t) - n*u_i(A_i(t)) and s_j is -1 if a(j)=i and +1 otherwise. The unit margin is lossless: there are finitely many maps, so any strict rational witness can be scaled to meet it. Repeat, batching cuts from distinct surviving maps when useful. If no partition exists, output the integer-scaled matrix and an independent exhaustive count of surviving maps at each prefix. If the cuts are infeasible, that excludes the entire size, not just a tested alphabet; then increase m. Treat a timeout as inconclusive."
  }
}
