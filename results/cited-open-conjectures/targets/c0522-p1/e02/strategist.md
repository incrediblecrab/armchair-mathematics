[
  {
    "idea": "At (k,n)=(4,16), search for a diameter-three complement H rooted at a K_{3,5} minus one edge xy, with every 8-set matchable in G.",
    "why": "The distance-three pool rule forces the six auxiliary vertices to split 2+4, giving exactly this required subgraph, not necessarily induced. The all-matchable restriction loses no remaining counterexample at (4,16): a bad half with a Tutte set of size t=2 or 3 leaves a core C of size 8−t with at least t+2 odd components. G−C has minimum degree at least t+2≥4 on 8+t vertices, hence contains a 4-matching. That matching leaves C plus only t vertices, contradicting extendability. The log excludes the remaining paired 3+5 case.",
    "compute": "Fix the rooted subgraph in H, impose Δ(H)≤5 and no common neighbor of x,y, and split SAT runs by the induced graph on the four-vertex pool. By Tutte, a bad 8-set exists exactly when H contains a complete multipartite subgraph with t+2 positive odd parts totaling 8−t, for some 0≤t≤3. Forbid these patterns in H and require one to appear after each missing edge is inserted.",
    "progress_signal": "A certified UNSAT root slice excludes a whole pool type. For a model, output G, verify all 12,870 half-set matching counts are positive, and record for each edge uv a half S with p(S)=p(S−{u,v})>0, where p counts perfect matchings."
  },
  {
    "idea": "At (5,20), look for complementary unmatchable halves in a four-row graph whose edges distinguish equal column labels from unequal ones.",
    "why": "Use vertices (i,a) with four rows and five labels. Between two rows, the equal-label matching and its complement can be chosen independently. Thus an aligned edge can be forced without forcing an entire join, and no triangle or bad-half partition is planted. This targets the exceptional order n=4k, where a bad half need not disqualify G.",
    "compute": "Enumerate all 2^4·4^6=65,536 graphs: each row is complete or empty, and each row pair has the four choices above. Quotient by row permutations; retain δ(G)≥12 and connected complements of diameter at most three. Compute exact p(S) by memoizing the histogram of the five column masks. Complementing each mask gives V−S. Require p(S)>0 iff p(V−S)>0 for every half, with at least one zero.",
    "progress_signal": "Among graphs passing half closure, report the smallest number of edge orbits still lacking a deletion witness. Zero is a hit only with an explicit row specification and, for each orbit representative uv, a half S containing u,v with p(V−S)>0 and p(S)=p(S−{u,v})>0."
  },
  {
    "idea": "At (5,18), test complements built from signed double covers of connected 4-regular graphs on nine vertices, with an edge joining the two copies of each vertex.",
    "why": "These complements are 5-regular, so δ(G)=12. Each base edge lifts to a parallel or crossed matching; cycle signs change common neighborhoods without changing degrees. Unlike a plain double cover, the edge joining each pair of copies removes that pair from the list needing a deletion witness. Here n<4k, so Theorem 2.1 requires every residual 8-set to be matchable.",
    "compute": "Enumerate the unlabeled bases. Swapping the two copies at a vertex lets every spanning-tree sign be fixed, leaving only 2^(18−8)=1,024 signings per base. Reject by the diameter and pool tests first. On survivors, use subset matching DP to check every 8-set, then scan sets with forced edges, checking their 10-vertex complements before crediting a witness.",
    "progress_signal": "Tabulate separately the signings that fail the pool test, fail 8-set matchability, or pass both but retain a dispensable edge. A hit is reproducible from the base edge list, sign bits, and one exact residual-set witness per edge of G."
  }
]
