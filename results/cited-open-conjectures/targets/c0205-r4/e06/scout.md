I don’t know a pre-paper counterexample. The most useful construction I know is to **choose the perfect matching last** in a bipartite graph. One matching test then decides whether that graph can yield a counterexample, without guessing which vertices should have low indegree or low outdegree.

**Bipartite construction.** The relevant literature is on \(k\)-extendable bipartite graphs; a classical reference is Plummer’s *On \(n\)-extendable graphs* (1980). The test follows directly from Hall’s theorem. Take a simple bipartite graph \(B=(L,R;E)\) with \(n\ge k+1\) vertices on each side and a perfect matching \(M=\{x_i y_i\}\). Make \(i\to j\) an arc for each nonmatching edge \(x_i y_j\). Strong \(k\)-connectivity is exactly the expansion condition
\[
|N_B(U)|\ge |U|+k \qquad(0<|U|\le n-k,\ U\subseteq L),
\]
because the matched partners account for \(|U|\) neighbors and the others are precisely the external out-neighbors.

This gives an exact construction filter. Start with \(B\) satisfying expansion. **Force** into \(M\) every edge whose deletion preserves expansion, and **forbid** every edge whose two ends both have degree \(k+1\). If a perfect matching respects those constraints, the resulting digraph is a counterexample: every nonmatching edge is critical, and no matched pair gives a vertex of degrees \((k,k)\). Conversely, the bipartite representation of any counterexample passes this test. Requiring *every* edge of \(B\) to be critical would miss candidates, since matching edges do not represent arcs.

For the three proposed searches:

1. **\(k=3,n=17\): prime-order circulants.** Cauchy–Davenport shows that *every* three-offset starting circulant is strongly 3-connected: for \(C=\{0\}\cup\{\text{offsets}\}\), \(|U+C|\ge\min(7,|U|+3)\). Only the subsequent edits can spoil connectivity. There is also an exact degree filter: if the extra arc is \(q_a\to p_b\), the deleted internal \(P\)-arcs must have head-index multiset \(\{2,4,b\}\), and the deleted internal \(Q\)-arcs must have tail-index multiset \(\{2,4,a\}\). Multiplicities matter: 2 and 4 are precisely the double-covered triple indices.
2. **\(k=3,n=13\): matching and local cuts.** With \(R\) deleted, the \(P\to Q\) arcs must contain a matching of size two; otherwise one more vertex deletion blocks all passage from \(P\) to \(Q\). For criticality, directed Menger gives an exact test without any interval assumption: once \(D\) is known to be strongly \(k\)-connected, \(e=u\to v\) is critical iff the minimum \(u\)-to-\(v\) vertex separator in \(D-e\) has size \(k-1\). A vertex-splitting max-flow returns the deletion witness itself. Testing just the endpoints suffices because any surviving \(u\)-to-\(v\) path can replace the deleted arc.
3. **\(k=4,n=14\): reverse the witness, not just the arc.** The partner involution \(\tau\) sends a cut witness \((X,S,Y)\) to \((\tau(Y),\tau(S),\tau(X))\). In particular, **do not require an invariant witness for the fixed diagonal arc**: its separator has size three, whereas every \(\tau\)-invariant vertex set has even size. If that arc is critical, its witnesses necessarily come in distinct pairs.

These are filters and certificate methods, not computed search outcomes. I have no bridge maximum, UNSAT result, or certified object from which to conclude that the proposed \(k\ge3\) analogue is false.
