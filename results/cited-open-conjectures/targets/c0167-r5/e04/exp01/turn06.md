REPORT:

**No counterexample exists in the locked three-port family.** In fact, for two anticomplete nonempty cliques and three independent port classes, every connected graph in the model satisfies the stronger inequality \(m>\lambda_1(\lambda_2+1)\), for arbitrary mask and port multiplicities. Since \(\lambda_1R\ge m\), this gives \(R>\lambda_2+1\). It does not settle the conjecture for general graphs.

The exact inertia screen excluded **17,411 of 35,583** connected locked support orbits at unit multiplicity. Of these, 1,881 had \(\lambda_3=1\) exactly, and 15,076 had no induced \(3K_2\). All 28,029 surviving instances across the six uniform profiles tested had strictly positive product gap.

| Port joins | Connected orbits | Unit survivors | Patterns surviving **every** multiplicity assignment |
|---|---:|---:|---|
| None | 4,699 | 1,860 | 1:7, 3:5, 3:7, 7:7 |
| 01 | 13,008 | 4,845 | 3:5, 3:7, 4:7 |
| 01, 02 | 13,096 | 7,436 | 1:6, 1:7, 2:5, 2:7, 3:5, 3:7, 6:7, 7:7 |
| 01, 02, 12 | 4,780 | 4,031 | 1:7, 3:5, 3:7, 7:7 |

Here `e:f` means **one occupied mask per clique**, with decimal masks \(e,f\) and bit \(i\) denoting port \(i\), modulo side swap and port symmetries. Every unlisted pattern failed the inertia screen when all occupied cells had 12 copies. A small example showing why the spectral test matters is \(C_6\) with one pendant vertex: its characteristic polynomial is \(x(x^2-1)(x^4-6x^2+7)\), so \(\lambda_3=1\), although it contains no induced \(3K_2\).

**Exact product certificate for the survivors.** Write \(L=\lambda_1,\ t=\lambda_2\). The trace identities give
\[
2[m-L(t+1)]=(L-t)(L-t-1)+\sum_{j\ge3}\lambda_j(\lambda_j+1).
\]
There are at most **three** eigenvalues in \((-1,0)\): compress each port class to its constant vector, discarding only zero modes, then delete the three port coordinates. What remains is the adjacency matrix of two disjoint cliques. Interlacing puts the sixth compressed eigenvalue, if present, at most at \(-1\), and the second at least at zero. Thus at most three tail terms cost \(1/4\) each; the spectral-gap term costs at most another \(1/4\).

An induced \(P_4\), \(C_4\), or claw pays that entire cost: by interlacing its least eigenvalue forces a tail contribution of at least \(1\), \(2\), or \(3-\sqrt3\), respectively. The resulting product inequality is strict even for \(P_4\): equality would require a tail eigenvalue of \(-1/2\), impossible for an integer adjacency matrix.

The motif-free case also has a strict certificate. Without induced \(P_4\) or \(C_4\), adjacent closed neighborhoods are nested, so every connected induced subgraph has a universal vertex. Removing all universal vertices therefore disconnects this noncomplete graph; claw-freeness forces the remainder to be two cliques. The graph is consequently \(K_u\vee(K_b\sqcup K_d)\). All but three eigenvalues are \(-1\) by clique contrasts, and an induced \(P_3\) forces the least eigenvalue to be at most \(-\sqrt2\). The same identity now gives
\[
m-L(t+1)\ \ge\ \frac78-\frac{\sqrt2}{2}\ >0.
\]
Thus the inertia screen is effective, but even its permanent survivors cannot violate the conjecture.
