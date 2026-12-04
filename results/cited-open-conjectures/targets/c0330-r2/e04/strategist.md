[
  {
    "idea": "At (s,k,n)=(4,3,12), search for a complement F with independence number 6 and 25–27 edges.",
    "why": "An independent six-set I leaves only six vertices C to search around. Every vertex of C needs at least two neighbors in I, or those seven vertices already give K4 ∨ P3 in the host. Since Δ(F)=5 in this window, summing degrees over C gives |E(F[C])| ≤ 30−|E(F)| ≤ 5. This reduces the search to a sparse six-vertex graph and a 6-by-6 incidence matrix.",
    "compute": "Enumerate F[C] up to isomorphism, then solve for the 36 cross-edge bits with the columns for I sorted. For each of the 792 seven-sets T require |E(F[T])| ≥ 2. For each selected edge xy require some T containing x,y with |E(F[T])| = 2. These constraints are exact because K4 ∨ P3 is K7 minus one edge; the join benchmark is 42 host edges, or 24 complement edges.",
    "progress_signal": "A solution yields a short certificate: the complement edge list, the minimum seven-set edge count, and one tight seven-set per edge. Exhaustion rules out the entire independence-number-6 branch, not just one attachment pattern."
  },
  {
    "idea": "At k=4 and n−s=11, test whether unequal twin classes can replace universal centers, for s=4,5.",
    "why": "The path benchmark jumps from 5 edges at order 10 to 7 at order 11. There is also a possible saving as s grows: increasing n and s together raises the join benchmark by n, whereas duplicating a nonuniversal vertex as an adjacent twin costs only d(v)+1 < n. The question is whether saturation survives; it need not be assumed.",
    "compute": "Use each of the 156 unlabeled six-vertex graphs as a quotient. Replace its vertices by positive-sized cliques totaling n=15 or 16, optionally making one class independent; put all edges between classes precisely on quotient edges. This gives fewer than 5.5 million assignments before filtering. Discard universal vertices and require at least 49 complement edges, since C(11,2)−sat(11,P4)=48. Test the original graph and one addition per missing class-pair type, including a pair within the independent class. In each test enumerate s-cliques and look for a P4 in their common neighborhood.",
    "progress_signal": "A below-budget graph passes exactly when the original has no witness and every missing-pair type has one. Class permutations then give witnesses for every individual missing edge. Exhaustion gives a result for the specified unequal-class family without assuming cyclic symmetry."
  },
  {
    "idea": "At (s,k,n)=(4,6,14), trade four center-to-tree edges for three tree chords that let branch vertices serve as replacement centers.",
    "why": "Start with K4 joined to the ten-vertex tree consisting of a root, three children, and two leaves per child. The join has 55 edges, exactly the benchmark. Inserting the triangle on the three children, for example, raises each child's host degree from 7 to 9 before deletions, enough to serve as a center. This targets the obstruction that defeated the C4 attachment: an added edge may now be witnessed by a different center clique.",
    "compute": "Choose two of the four internal tree vertices, up to symmetry, and insert three distinct tree nonedges each incident to at least one of the chosen vertices. Delete one tree adjacency from each original center, allowing repeated tree endpoints. There are at most 2·C(12,3)·C(13,4)=314600 assignments, all with 54 edges. For each graph and each addition, enumerate four-cliques among vertices then of degree at least 9 and test for a six-vertex path in their common neighborhood.",
    "progress_signal": "Test the four deleted center adjacencies first. A copy-free candidate that repairs all four merits the remaining 33 addition tests. A counterexample certificate is a 54-edge graph, a negative common-neighborhood path check for every original four-clique, and a center clique plus ordered path for each of its 37 missing edges."
  }
]
