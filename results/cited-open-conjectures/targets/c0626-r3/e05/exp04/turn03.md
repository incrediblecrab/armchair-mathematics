REPORT:

**No counterexample survives in either family.** Some 42-term cores admit two extra terms while still avoiding both 8- and 24-term zero sums, but none admits a third, even with repetitions allowed.

Each entry counts labelled cores together with an unordered multiset of \(j\) extra terms for which both indexed counts remain zero.

| Core family | Cores tested | \(j=0\) | \(j=1\) | \(j=2\) | \(j=3\) | \(j=4\) |
|---|---:|---:|---:|---:|---:|---:|
| Singular \(A_i=\mathbf1-e_i+4E_i\) | 4,096 | 400 | 8,960 | 4,480 | 0 | 0 |
| All lifts of \(110,101,111\) | 2,097,152 | 3,200 | 71,680 | 35,840 | 0 | 0 |

For each surviving core, I computed its indexed counts \(F(t,h)\). An extension \(R\) survived precisely when \(N_T=\sum_{J\subseteq R}F(T-|J|,-\sigma(J))=0\) for both \(T=8,24\), with \(J\) ranging over subsets of **positions**.

The 8-test loses no counterexample at the required length \(46=24+D(G)-1\), since \(D(G)=23\). Tagging terms by \(1\in C_8\) shows that any 30 terms contain an 8-, 16-, or 24-term zero sum. After reserving an 8-sum, apply this to 30 remaining terms: a 16- or 24-sum finishes immediately; a second 8-sum leaves 30 terms, where any of the three outcomes finishes. Thus **every four-term completion tested has \(N_{24}>0\)**. This rules out the hypothesis, not a counterexample elsewhere.
