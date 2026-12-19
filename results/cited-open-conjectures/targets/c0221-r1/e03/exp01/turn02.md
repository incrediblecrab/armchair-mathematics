REPORT:

**Mixed column parity does not obstruct lifting in this block.** For \(G(2,4)\), two sets, ordered parities \((1,1,0,0)\), and bidegree \((5,5)\), the classical and formal kernels both have dimension **10**. Every classical harmonic lifts, although no nonzero one remains harmonic unchanged.

| Signs \((12),(34)\) | Matrix shape | Rank over \(\mathbb Q\) at \(0\) | Ranks at \(1,2\bmod 65537\) | Formal nullity | \(\dim(K_1+\cdots+K_6)\) |
|---|---:|---:|---:|---:|---:|
| \(+,+\) | \(225\times116\) | 115 | 115, 115 | 1 | 6 |
| \(+,-\) | \(159\times96\) | 94 | 94, 94 | 2 | 12 |
| \(-,+\) | \(171\times100\) | 98 | 98, 98 | 2 | 12 |
| \(-,-\) | \(113\times80\) | 75 | 75, 75 | 5 | 20 |

**Exact certificate.** Write \(A(q)=C+qL\) for the stacked lowering matrix and \(K_i=\ker_{\mathbb Q}A(i)\). In every sector, rational elimination gave \(K_0\subseteq K_1+\cdots+K_6\). Thus for each classical basis vector \(v_0\), choose \(v_i\in K_i\) with \(\sum_{i=0}^6v_i=0\). Then
\[
F(q)=\sum_{i=0}^6v_i\prod_{\substack{0\le j\le6\\j\ne i}}(q-j)
\]
has degree at most five and \(F(0)=720v_0\). The polynomial \(A(q)F(q)\) has degree at most six and vanishes at all seven nodes, so it is identically zero. This identity was also checked coefficientwise for all ten lifts. Their independence at zero gives independence over \(\mathbb Q(q)\); specialization bounds the formal nullity from above by ten.

To rebuild \(A(q)\), use divided-power orbit vectors with coefficient \(+1\) on the representative sorted lexicographically within each column pair, extending by the two swap signs. Omit a repeated pair for a negative swap. For each target representative \(B\) and feasible lowering index \(d\) of total order \(2,4,6,8\), raise column \(j\) by \(d\), sort back to its source representative, and add the sorting sign times \(1+q|B_j|\) to that entry. Order ten vanishes by parity. The orbit labels and integer polynomial lift coefficients were saved in `g24-mixed-55-lg_gkoi2.json.gz`.

Since row \(GL_2\) preserves the residue block and swap sectors, any classical quotient lost under specialization would be a polynomial \(GL_2\)-module of total degree ten. Every such nonzero module contains weight \((5,5)\). Equality there therefore rules out a loss at **every bidegree of total ten in this residue block**, not just the sampled weight. This block yields no counterexample; the general conjecture is not settled by the test.
