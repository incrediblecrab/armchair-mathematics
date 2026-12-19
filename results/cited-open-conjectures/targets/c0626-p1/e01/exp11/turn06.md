REPORT:

**No counterexample was found. The \(q=3\) search rules out the entire proposed \(K_6\) family:** every one of its 122,459,913,657 labelled multiplicity tables contains a 36-term zero sum. The \(K_7\) extension is mostly ruled out but remains open.

| Edge-sum family | \(D(G)\) | Sequence length \(36+D(G)-1\) | Tables certified to have \(N_{36}>0\) | Tables unresolved |
|---|---:|---:|---:|---:|
| \(K_6,\ G=C_9^3\oplus C_3^2\) | 29 | 64 | 122,459,913,657 | 0 |
| \(K_7,\ G=C_9^3\oplus C_3^3\) | 31 | 66 | 5,804,285,969,719,689 | 11,104,358,311,872 |

In both cases \(n=9\) and \(\lceil D(G)/n\rceil=4\), so a counterexample at the tested length requires \(N_{36}=0\). For \(K_6\), writing each edge multiplicity as \(3T_e+r_e\), 110,466,622,887 tables already had a witness using whole triples. For every remaining table, an exhaustive ternary dominance computation found residual edges selectable within \(r_e\) that completed a whole-triple selection to 36 edges with the required degrees.

The cut test gave an independent check on all 28,215 extreme \(K_6\) tables: even the minimum was **seven feasible degree demands**, not zero. One table attaining that minimum has eight copies of each edge \(01,02,05,12,15,23,24,25\) and no others, with vertices \(0,1,2\) the order-nine generators, \(3,4\) the order-three generators, and \(5\) the zero vertex. Direct indexed subsequence counting gave **\(N_{36}=7,311,951,121,328\)**.

For \(K_7\), the unresolved tables lie in 28 of 3,194 aggregate classes. They are search-budget gaps, not candidate counterexamples. The evidence is decisive against the specified \(K_6\) obstruction, but it does not settle the conjecture.
