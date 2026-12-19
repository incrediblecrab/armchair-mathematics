REPORT:

**No counterexample.** Of the 42 three-row Schur coefficients tested, 12 were nonzero, and none had a negative coefficient of \(q\). The nonzero counts were \(3/5\) for \(\mu=(5,3)\), \(2/7\) for \((6,3)\), \(4/14\) for \((8,5)\), and \(3/16\) for \((9,5)\). All 25 one- and two-row targets vanished.

I computed the signed row transfer from (2.5), multiplied by the three-variable Vandermonde, extracted the coefficient at \(\lambda+(2,1,0)\), and divided exactly by \((q-1)^{|\mu|}\). The table gives **every nonzero result** for the normalization \(F\) in the question. A row with entries \(d\) and \((r_0,r_1,\ldots)\) means
\[
[s_\lambda]F=q^d C_{\mu,h}(q)\sum_{j\ge0}r_jq^j,\qquad
C_{\mu,h}(q)=\prod_{c\in\mu}[\operatorname{arm}(c)+1-h\operatorname{leg}(c)]_q.
\]
Every argument in this product is positive. The common factor was removed only after checking the signs of the full coefficient.

| \(k\) | \(\mu\) | \(\lambda\) | \(d\) | Residual coefficients, lowest degree first |
|---:|---|---|---:|---|
| −2 | (5,3) | (4,3,1) | 9 | 1, 2, 1 |
| −2 | (5,3) | (4,2,2) | 8 | 1, 3, 4, 3, 1 |
| −2 | (5,3) | (3,3,2) | 7 | 1, 4, 8, 10, 8, 4, 1 |
| −2 | (6,3) | (4,3,2) | 10 | 1, 1 |
| −2 | (6,3) | (3,3,3) | 9 | 1, 1, 1, 1 |
| −3 | (8,5) | (6,5,2) | 26 | 1, 2, 3, 2, 1 |
| −3 | (8,5) | (6,4,3) | 24 | 1, 4, 9, 14, 16, 14, 9, 4, 1 |
| −3 | (8,5) | (5,5,3) | 23 | 1, 4, 10, 18, 25, 28, 25, 18, 10, 4, 1 |
| −3 | (8,5) | (5,4,4) | 22 | 1, 4, 11, 22, 35, 46, 50, 46, 35, 22, 11, 4, 1 |
| −3 | (9,5) | (6,5,3) | 28 | 1, 1, 1 |
| −3 | (9,5) | (6,4,4) | 27 | 1, 1, 2, 1, 1 |
| −3 | (9,5) | (5,5,4) | 26 | 1, 2, 3, 3, 3, 2, 1 |

Three-variable specialization preserves each Schur coefficient indexed by at most three rows, so this rules out the proposed counterexamples at \(h=2,3\) in the full symmetric function. The evidence supports Wilson’s conjecture on these targets; it does not decide the general statement.
