[
  {
    "idea": "Look for a tight Hamiltonian graph with one vertex that belongs to no maximum independent set.",
    "why": "If α(G)=3n/8, a distribution meeting demand 3/8 must use only maximum independent sets: its expected size is already at least α(G). A single missed vertex would therefore refute the fractional extension without contradicting the proved independence bound or the historical attribution.",
    "compute": "Start with C16 on vertices 0 through 15. Use SAT to add a matching of chords of cyclic distance at least 3. Assign each chord to the inside or outside and forbid interleaving chords on the same side; this guarantees planarity, and the matching and distance constraints guarantee subcubicity and triangle-freeness. Require a chosen chord inside each of the 64 cycle-independent 7-sets and each of the 126 cycle-independent 6-sets containing vertex 0.",
    "progress_signal": "A satisfying chord list gives an immediate certificate: put weight 2 on vertex 0 and 1 elsewhere. The total is 17, but every independent set weighs at most 6, so 8·6<3·17. An UNSAT result excludes this mechanism for Hamiltonian graphs on 16 vertices, not the fractional conjecture."
  },
  {
    "idea": "Join two individually feasible planar patches whose independent sets cannot be coupled across a three-edge cut.",
    "why": "The three terminal inclusion probabilities do not determine which terminals occur together. Two patches might each meet demand 3/8 but require incompatible distributions on the eight terminal masks.",
    "compute": "Generate connected triangle-free subcubic planar patches on at most 10 vertices with three distinct degree-2 terminals on one face. Start with 12 nonisomorphic marked patches of largest exact χ_f at or below 8/3. Pair them, including self-pairs, and try all six terminal matchings, retaining planar joins. For each patch enumerate all independent sets. In one rational LP require a local distribution on each side covering every vertex to 3/8, and a joint mask table with those mask marginals, supported only on pairs that select no matched edge at both ends.",
    "progress_signal": "Exact infeasibility for a pair is decisive: any global distribution induces such a table, and any feasible table lifts by sampling each patch conditional on its mask. For a failing join, output its edges and nonnegative integer vertex weights u from the global dual; verify by enumeration that 8·max_I u(I)<3·sum_v u(v)."
  },
  {
    "idea": "Search for a planar graph within two degree-preserving edge switches of the generalized Petersen graph G(7,2).",
    "why": "This starts from a genuine obstruction outside the class: with edges a_i a_(i+1), b_i b_(i+2), and a_i b_i modulo 7, the seed has 14 vertices and α=5, but is nonplanar. A switch that restores planarity must lose the uniform-weight obstruction; it need not lose every nonuniform one.",
    "compute": "Verify the seed on its 16,384 vertex subsets. At depths one and two, replace two disjoint edges by either other pairing of their endpoints, rejecting nonsimple graphs and deduplicating up to isomorphism. Allow nonplanar intermediates. For each planar triangle-free result, enumerate maximal independent sets and solve the rational LP maximizing sum_v u(v) subject to u≥0 and u(I)≤1 for every listed set.",
    "progress_signal": "Only a planar output with exact objective strictly above 8/3 counts. Save the switch sequence, clear the weight denominators, and recheck the strict weighted inequality over all subsets. If none passes, report the largest exact planar value reached; the nonplanar seed is only a control."
  }
]
