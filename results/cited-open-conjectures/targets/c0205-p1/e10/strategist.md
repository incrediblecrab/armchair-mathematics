[
  {
    "idea": "At k=3, look for a counterexample containing a spanning bidirected theta: two terminals joined by three internally disjoint paths of edge lengths (4,4,5), (4,5,5), or (5,5,5). Allow arbitrary additional arcs.",
    "why": "Deleting both terminals leaves three components, not the two intervals of a Hamiltonian cycle. One deletion pair can therefore certify several different chords. The fixed core also makes it cheap to enforce all witnesses on the same completion.",
    "compute": "For each set S of at most two vertices, compute the components of the surviving core. For every nonempty proper union X of components, require a selected chord leaving X outside S. A selected chord is critical exactly when it is the sole selected chord in one of these clauses. For each core arc e, enumerate the analogous cuts after deleting e and S: require one with the tail in X, the head outside, and no surviving core arc or selected chord crossing. Solve these constraints jointly with the exclusion of (3,3) vertices.",
    "progress_signal": "UNSAT excludes every chord completion of that theta, not just sampled orientations. For SAT, export the adjacency masks, degree pairs, forward and reverse reachability trees for each S, and a sole-crossing cut for every arc."
  },
  {
    "idea": "At k=4, change the perfect matching of a fixed bipartite graph rather than augmenting it. A minimal digraph with a (4,4) vertex may have a second matching whose contraction is still minimal but has no such vertex.",
    "why": "In the matrix G=I+A(D), a (4,4) vertex is a matched degree-5 row and degree-5 column. Minimality does not require every edge of G to be critical: it requires every removable edge to lie in the chosen matching. These two requirements can be tested by one constrained matching computation.",
    "compute": "At orders 15 and 16, generate minimal 4-strong seeds by fixed-seed, shuffled greedy arc deletion, skipping seeds with more than n degree-5 rows and columns combined. Only original diagonal edges can be removable in G. Find their set R by deleting each diagonal edge and checking |N(T)| >= |T|+4 for every row set with 1 <= |T| <= n-4. Force R into the new matching, discard its endpoints, forbid degree-5 to degree-5 pairs using the original degrees, and find a maximum matching on the remainder.",
    "progress_signal": "Report the smallest residual matching deficiency n-|R|-matching_size. Zero gives an explicit new contraction to certify by vertex deletions and per-arc cuts. Positive deficiency rules out every re-pairing of that seed, but not untested seeds."
  },
  {
    "idea": "At k=3, search ordered digraphs with exactly six backward arcs, the minimum allowed by indegree three. Test orders 18 and 20.",
    "why": "The first three vertices need at least 3+2+1 backward entries; the last three need 1+2+3 backward exits. At equality the return arcs are forced: label the first and last triples A1,A2,A3 and B1,B2,B3 in order; then Bi→Aj occurs exactly for j<=i. All six are degree-critical. The search can concentrate on forward heavy arcs without assuming interval neighborhoods.",
    "compute": "Force all forward arcs within each end triple. Assign (indegree,outdegree)=(3,4) on A and (4,3) on B. In the middle, test both alternating strings of these two types and strings obtained by one adjacent swap. Start with forward spans at most six, then remove the span cap for the two alternating strings. Use common arc variables for all heavy-arc separator witnesses; whenever a candidate fails strong connectivity after deleting a pair, add the violated directed-cut clause.",
    "progress_signal": "For each role string, record the minimum number of removable heavy arcs in one strong completion, distinguishing a proven minimum from a search bound. Only zero counts as a hit: retain the ordered arc list, degree table, all deletion checks, and one separator partition per arc."
  }
]
