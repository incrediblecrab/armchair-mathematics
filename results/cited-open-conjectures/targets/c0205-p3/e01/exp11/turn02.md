REPORT:
**No counterexample. Fully bidirected and \(k\)-regular digraphs can be excluded for every \(k\), not just for the tested parameters.** For \(2\le k\le6\), all 60 controls passed every vertex-deletion check, and every arc had a verified criticality witness.

| Control | Parameters tested | Graphs | Sets \(S\), \(\lvert S\rvert<k\), checked | Arcs certified critical | Vertices with both degrees \(k\) |
|---|---|---:|---:|---:|---|
| Directed cycle power | \(k+1\le n\le2k+3\) | 35 | 19,130 | 1,365 | \(n\) |
| Bidirected \(K_{k,n}\) | \(k\le n\le k+4\) | 25 | 24,729 | 1,300 | \(2k\) if \(n=k\); \(n\) otherwise |

**Cycle certificate.** On \(\mathbb Z/n\mathbb Z\), put arcs from \(u\) to \(u+1,\ldots,u+k\). After fewer than \(k\) vertex deletions, consecutive survivors in cyclic order are at most \(k\) steps apart, so they form a spanning directed cycle. For each arc \(u\to v\), delete that arc and the vertices \(N^+(u)\setminus\{v\}\). Both endpoints survive, but \(u\) has no outgoing arc.

**Bipartite certificate.** Let \(A,B\) have sizes \(k,n\), with both arcs on every cross-pair. Fewer than \(k\) vertex deletions leave both parts nonempty, so the remainder is strongly connected. For any arc between \(a\in A\) and \(b\in B\), delete the arc and \(A\setminus\{a\}\). Then \(b\) has indegree zero if \(a\to b\) was deleted, or outdegree zero if \(b\to a\) was deleted.

The exclusion extends beyond the controls: in a \(k\)-regular digraph every vertex already has both degrees \(k\). If a fully bidirected digraph is minimally strongly \(k\)-connected, its underlying graph is minimally \(k\)-connected: a removable undirected edge would leave a \(k\)-connected graph whose bidirection still witnesses strong \(k\)-connectivity after deleting either single arc. Halin’s theorem then supplies a degree-\(k\) vertex, with both directed degrees \(k\). Neither class challenges the \(k=2\) theorem, and excluding them does not settle the higher-\(k\) analogue.
