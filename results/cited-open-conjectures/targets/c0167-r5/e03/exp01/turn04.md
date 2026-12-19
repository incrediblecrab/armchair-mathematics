REPORT:

**No counterexample. Every graph in the proposed family with a nontrivial feasible parity shift satisfies \(m>\lambda_1(\lambda_2+1)\), regardless of clique sizes, port sizes, or port joins.** Since \(\lambda_1R\ge m\), minimizing \(R\) anywhere in such a shift orbit cannot refute the conjecture. Seeds with both shifts locked are not covered by this proof.

Write \(L=\lambda_1,\ t=\lambda_2\), let \(q,p\) be the clique sizes, and let \(k\in\{1,2\}\) count the cliques admitting a nonzero shift. The exact uniform bounds are
\[
m-L(t+1)\ \ge\
\begin{cases}
(3\sqrt5-5)/4,&k=1,\\
5/2,&k=2.
\end{cases}
\]

The certificate uses four vertices in each movable clique: feasibility guarantees that all four masks of one parity occur. Their \(4\times3\) incidence matrix \(B\) satisfies \(V^\top V=V^\top B=I_3\) and \(V^\top\mathbf1=0\), where \(V=B-\tfrac12\mathbf1\mathbf1^\top\). For each port \(i\), pair its normalized class indicator with the normalized sum of the \(i\)-th contrast vectors across the \(k\) movable cliques. The compression of \(A\) to this plane is
\[
\begin{pmatrix}-1&\sqrt{kh_i}\\ \sqrt{kh_i}&0\end{pmatrix},
\qquad -a_i=-\frac{1+\sqrt{1+4kh_i}}2.
\]
The three planes are mutually orthogonal; they need not be invariant. Their negative Ritz vectors, together with the remaining \(q+p-5\) clique contrasts of Rayleigh quotient \(-1\), give
\[
\sum_{\lambda_j<0}\lambda_j^2\ \ge\ q+p-5+\sum_i a_i^2
\]
by convexity of \(x\mapsto\min(x,0)^2\). The anticomplete cliques give \(t\ge0\), and the positive and negative supports of a \(t\)-eigenvector each contain at least \(t+1\) vertices, by the eigenvector equation at their extrema. Thus \(2t+1\le n-1\). Substituting into the trace identity gives
\[
2[m-L(t+1)]
=(L-t-1)^2+\sum_{j\ge3}\lambda_j^2-(2t+1)
\ \ge\ \sum_i(a_i^2-1-h_i)-1.
\]
Each summand increases with \(h_i\ge1\); setting all three to one gives the displayed bounds.

**Exact computation agreed with the proof.** Full-adjacency inertia bounds screened out all 24,955 connected seeds in the mixed search. In one two-movable-clique example, all four shifts had the same full characteristic polynomial but distinct \(R\) values. With singleton ports, all three port joins, and mask counts in order \(0,\ldots,7\) of \((0,1,1,0,1,0,0,7)\) and \((9,0,0,1,0,1,1,0)\), the minimizing shifts were \((1,0)\). The certified minimum gap \(R-t-1\) was in \([795503094475,795503094477]/10^{12}\).

For locked seeds, a separate exhaustive grid allowed one exceptional mask per clique, all mask choices and port joins, \(p\in\{8,64,1024\}\), \(q-p\in\{0,1,2,3\}\), and \(h\in\{(1,1,1),(1,2,7),(2,5,13)\}\). All **1,078,920 connected tuples** had \(m>L(t+1)\) by exact inertia. The evidence favors the conjecture; the parity-shift mechanism is ruled out, not the unrestricted counterexample search.
