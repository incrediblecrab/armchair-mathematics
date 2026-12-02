REPORT:

The paired \(3+7\) case at \((k,\nu)=(5,20)\) yields **no counterexample** with \(\delta(G)\ge12\). Every one of the **27,449** degree-admissible labeled completions containing the forced \(K_{4,4}\) fails **5-extendability itself**. No minimality test was needed.

Write \(H=\overline G\), with triples \(A,B\) joined in \(H\) to their respective seven-sets \(X,Y\). The \(K_{4,4}\) restriction loses no minimal candidate: if an edge \(ab\), \(a\in A,b\in B\), is forced in a residual perfect matching, each of its four other matching edges must lie within \(X\) or within \(Y\), or a two-edge switch avoids \(ab\). Both pools are used since neither holds eight vertices. A \(G\)-edge between the used pools would give a three-edge switch avoiding \(ab\), so the pools are completely joined in \(H\). Each pool vertex already has three neighbors in its home triple, and \(\Delta(H)\le7\). The eight used vertices therefore split \(4+4\), giving pools \(P\subset X\), \(Q\subset Y\).

Only the six vertices outside \(A\cup B\cup P\cup Q\) retain degree slots. Of their \(2^{15}=32,768\) labeled edge masks, 27,449 meet the degree bound. Exact perfect-matching counts on 3,498 occupancies, covering all \(\binom{20}{10}=184,756\) labeled halves, found **zero** completions satisfying complementary-half closure.

**Two fixed halves suffice to certify every rejection.** Fix \(p\in P,q\in Q\), and take \(S_P=(P\setminus\{p\})\cup A\cup Q\) and \(S_Q=(Q\setminus\{q\})\cup B\cup P\). Each induces \(K_3\sqcup K_7\) in \(G\), so neither has a perfect matching. Independently enumerating the pairings of their complements gave:

| Complements having a perfect matching | Labeled completions |
|---|---:|
| Both | 27,419 |
| Only \(V\setminus S_P\) | 15 |
| Only \(V\setminus S_Q\) | 15 |
| Neither | 0 |

In fact, the larger of the two exterior perfect-matching counts was always at least **12**, with equality in 30 completions. Thus every completion has a 5-matching leaving one of these two unmatchable halves, exactly the obstruction in the paper’s definition. This excludes the paired \(3+7\) hypothesis, not the conjecture as a whole.
