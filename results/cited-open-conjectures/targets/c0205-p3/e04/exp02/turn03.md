REPORT:

**The minimum-heavy control is confirmed, but the entire family is ruled out as a counterexample.** For every \(k\ge3\) and \(t\ge2\), the digraph is strongly \(k\)-connected and has no vertex of degree pair \((k,k)\). Exactly \(U=h=kt+k=n/2+k\) arcs are removable: **every heavy arc and no other arc**.

The computation checked strong connectivity by forward and reverse reachability after vertex deletion, both in the intact graph and after each single-arc deletion. All intact graphs passed every required deletion set.

| \(k\) | \(t\) | \(n\) | Arcs | Sets \(\lvert S\rvert<k\) | Removable | Critical | Critical heavy |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 12 | 42 | 79 | 9 | 33 | 0 |
| 3 | 3 | 18 | 63 | 172 | 12 | 51 | 0 |
| 3 | 4 | 24 | 84 | 301 | 15 | 69 | 0 |
| 4 | 2 | 16 | 72 | 697 | 12 | 60 | 0 |

**Certificate for all parameters.** The \(kt\) vertices in the \(A\)-cliques have \((d^-,d^+)=(k,k+1)\); the \(kt\) vertices in the \(B\)-cliques have \((k+1,k)\). Thus \(E=kt\), \(p=J=0\), and the \(k\) arcs \(B_t\to A_1\) are exactly the tight-tail-to-tight-head arcs. The heavy arcs are the \(kt\) chords \(A_i\to B_i\) and the \(k\)-arc seam \(A_t\to B_1\). For each label, their undirected bipartite support is the path \(B_t-A_t-B_1-A_1\) plus the disjoint edges \(A_i-B_i\) for \(1<i<t\), hence a forest.

Any set of fewer than \(k\) deleted vertices misses one label everywhere. Every surviving vertex can reach and be reached from that label inside its clique. With **all chords removed**, the untouched label still traverses the original directed cycle. With **the whole seam removed instead**, it traverses the same cycle using the detour \(A_t\to B_t\to A_1\to B_1\). This certifies removability of each heavy arc. For every other arc \(xy\), deleting the other \(k-1\) out-neighbors of its tight tail, or the other \(k-1\) in-neighbors of its tight head, blocks \(x\to y\) in \(D-xy\).

Thus the heavy count attains the proposed minimum while the critical-heavy count stays zero. Moreover, removing even one heavy arc makes both endpoints \((k,k)\), so trimming this family to a minimally strongly \(k\)-connected spanning subdigraph cannot yield a counterexample either. The general higher-\(k\) question remains unresolved.
