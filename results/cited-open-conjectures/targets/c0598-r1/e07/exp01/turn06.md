REPORT:

**The two-mobile-cop shortcut is false.** One connected 169-vertex marked graph realizes all three required robber-winning states for each of seeds 0 and 4, yet has **no induced \(P_6\) containing \(s\)**. This is not a counterexample to Sivaraman’s conjecture.

**Construction.** Take vertices \(s,b,d\); vertices \(B_{i,t},D_{i,t}\) for \(i\in\{0,1,2,3\}\) and \(t\in\mathbb Z_{20}\); and six vertices \(z_A\), one for each two-element label set \(A\). Let \(I=\{1,4,7,9,13,15,19\}\). Use exactly these edges:

- Join \(s\) to \(b,d\), join \(b\) to every \(B_{i,t}\), and join \(d\) to every \(D_{i,t}\).
- Within each layer \(L\in\{B,D\}\), join \(L_{i,t}\) to \(L_{i,t\pm1}\) and \(L_{i,t\pm7}\). At each fixed \(t\), make the four \(L_{i,t}\) a clique.
- Join \(B_{i,t}\) to \(D_{j,w}\) iff \(i\ne j\) or \(w-t\notin I\). Join \(z_A\) to \(B_{i,t}\) and \(D_{i,t}\) iff \(i\in A\).

The graph has 7,042 edges. Set \(Q=V\setminus\{s,b,d\}\). Use \(c=B_{0,0}\), \(z=z_{\{0,1\}}\), \(r=D_{0,1}\), and \(u=B_{2,1}\). Taking \(v=z_{\{0,3\}}\) gives seed 0; taking \(v=z_{\{0,2\}}\) gives seed 4, with \(uv\) the only optional edge present.

**Exact certificate.** Exhaustive induced-path enumeration found zero marked \(P_6\)s in each of the three possible positions of \(s\) up to reversal: endpoint, second, and third. For every unordered cop pair \(C=(x,y)\), allowing repetitions and even allowing cops on \(s\), put \(S(C)=Q\setminus(N[x]\cup N[y])\). The computed minimum of \(\lvert N[t]\cap S(C)\rvert\) over all **2,356,536** triples with \(t\in Q\setminus\{x,y\}\) was **1**. Thus every safe state survives: a legal cop move from a safe state cannot land on the robber, and the minimum guarantees a safe reply to the new pair. All three prescribed states \((b,c;r),(c,z;u),(b,z;v)\) are safe for both seeds.

**Why the conjecture survives this example:** \(B_{0,0},\ldots,B_{0,6}\) induce a \(P_7\), so the graph is not \(P_k\)-free for \(5\le k\le7\). For \(k\ge8\), the dominating set \(\{b,d,B_{0,0},B_{1,0},B_{2,0}\}\) gives \(c(G)\le5\le k-3\).
