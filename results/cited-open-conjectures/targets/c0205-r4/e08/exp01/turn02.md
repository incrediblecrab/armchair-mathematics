REPORT:

**No counterexample exists in the balanced \((k,n)=(4,14)\) profile with 12 heavy arcs.** Both SAT instances were UNSAT before any connectivity cut was needed. No reversal symmetry was imposed.

| Light arcs \(\ell\) | Variables | Clauses | Checked RUP additions |
|---:|---:|---:|---:|
| 4 | 4,590 | 11,699 | 1,011 |
| 5 | 4,670 | 11,859 | 1,021 |

**Two leaf witnesses already explain the contradiction.** Label \(P=\{0,\ldots,6\}\), \(Q=\{7,\ldots,13\}\), with heavy paths \(7-0-8-1-9-2-10\) and \(3-11-4-12-5-13-6\), all heavy arcs directed \(Q\to P\). For each leaf arc, exactly 10 of 7,920 partitions survived the fixed-heavy-arc and leaf-degree checks. For \(7\to0\), all ten have \(X=\{2,7,10\}\) and \(P\setminus Y=\{2\}\). For \(10\to2\), all ten have \(X=\{0,7,10\}\) and \(P\setminus Y=\{0\}\).

Thus vertex 2 cannot send an arc to another vertex of \(P\): it would be a second crossing from \(X\) to \(Y\) in the first witness. The second witness gives the same conclusion for vertex 0. Both have outdegree four, so together they require **at least eight light arcs**. Yet \(Q\) receives 28 arcs, of which \(\ell\) come from \(P\), so its total outdegree is \(12+(28-\ell)\ge 7\cdot5\), forcing **\(\ell\le5\)**. This rules out the profile, not the general \(k\ge3\) question.
