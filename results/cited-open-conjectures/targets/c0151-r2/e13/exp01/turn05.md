REPORT:
No counterexample. Using the budget-partition results in the research log, the exact computation excludes a violation of (3) for **every clique-four independent-bag blow-up with at most 12 types**. The stationary SDP sufficed: none of the 388 final rational certificates needed a neighborhood-replacement multiplier.

Of 1,683 nonisomorphic saturated \(K_5\)-free 12-type templates, 1,069 failed both partition tests. Saturation was used only for enumeration. For each such parent \(H\) and type \(i\), I retained every column \(a\subseteq N_H(i)\) for which replacing just that neighborhood still failed both tests. This covers the **actual** columns after arbitrary edge deletions: if the one-row replacement admits a partition, every further edge deletion preserves that partition. The certificates checked 1,276,344 retained columns across the parents; none remained unresolved.

The exact bound is on a *putative violating maximizer*. Write \(C=\binom{I}{E}\) for its actual adjacency \(E\), \(S=CTC^\top\), and \(v_i=Ce_i\). Each certificate supplied rational \(D,b,y\), with \(b\ge0\), \(\sum_i y_i=1\), and
\[
K=\begin{pmatrix}0&\operatorname{diag}(b)/2\\
\operatorname{diag}(b)/2&\operatorname{diag}(y)\end{pmatrix}.
\]
Integer positive-definiteness checks verified \(D\succ0\) and \(D-K\succ0\). Since \(0\preceq S\preceq CWC^\top\), stationarity gives
\[
F+\tfrac34 b^\top x\ \le\ \langle K,S\rangle
\ \le\ \langle D,CWC^\top\rangle
=\sum_i x_i v_i^\top Dv_i.
\]
The largest certified column cost \(v_i^\top Dv_i-3b_i/4\) was
\[
\frac{38654262503}{68719476736}
=\frac9{16}-\frac{443161}{68719476736}.
\]
This contradicts \(F>9/16\); it is **not** a uniform gap for arbitrary bag weights. Smaller occupied supports are covered by splitting a positive bag into twin types, which preserves the graph and its weight optimum.

The replacement cuts did help on an individual mask: for `0x2f78db7ee1dbddeef`, the strengthened run certified \(F\le19766062039591/35184372088832<9/16\) in 41 LPs, while the unstrengthened run had not certified exclusion after 48. Thus the cuts can help the search, but they were unnecessary for exhaustion at order 12. The evidence favors (3); it does not settle larger supports.
