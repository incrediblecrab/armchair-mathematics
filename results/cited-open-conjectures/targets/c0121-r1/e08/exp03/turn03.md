REPORT:

**No counterexample. The directed-path exclusion holds at arbitrary powers.** In particular, increasing multiplicities or searching deeper inside a Laurent row cannot produce a counterexample in the specified \(A_8\) zigzag. More generally, an even-rank counterexample would require a triangle at which the positive-power factors use all three turns. This does not settle seed independence outside that class.

**Exact computations.** In the \(A_8\) zigzag, direct Ptolemy expansion agreed with the binary-height model for all 44 diagonals, totaling 353 Laurent terms, and \(\det B=1\). For \(M=p_{03}^2p_{04}p_{05}\), all 17,268 nonempty coordinate slices had interval support and passed log-concavity. In the stated seed order, one exact full row was
\[
[x^{(-4,q,-4,2,-2,1,-1,0)}]M=\binom4q\quad(0\le q\le4),
\]
and zero otherwise. Its central ratio \(6^2/(4\cdot4)=9/4\) was the exhaustive minimum. For the same three factors with powers \((5,7,9)\) and \((8,10,12)\), the minima over 160 sampled full rows each were \(100/81\) and \(15/13\): closer to equality, but both attained on scaled binomial rows.

In the branched \(A_6\) seed \((02,24,46,06,04,68)\), exactly 328 of 429 target triangulations met the turn condition. Direct Ptolemy multiplication for 655 monomials from those triangulations gave **718,368 nonempty rows, no internal zeros, and no failures in 59,996 interior comparisons**. Independently, the balanced signing count was positive and maximal for every one of the 48,368 even-total multisets of at most eight jointly directed paths in that dual tree.

**Why the exclusion extends beyond the computations.** At each triangle, at most two used turns impose consistent opposite-orientation constraints on incident edges. These local orientations extend along the dual tree, making every target path directed in one traversal order. In an overlay of two labeled height selections, every disagreement run therefore contributes one independently reversible sign on a directed subpath. Its edge-incidence column belongs to a totally unimodular network matrix \(D\).

Write \(N_D(b)=\#\{\sigma\in\{\pm1\}^m:D\sigma=b\}\). For an overlay with integral midpoint height, \(D\mathbf1\) is even. Total unimodularity gives an integral vertex of the nonempty polytope \(Dv=D\mathbf1/2,\ 0\le v\le1\), so \(N_D(0)\ge1\). Pairing signings of imbalances \(b,-b\) by their agreeing set \(S\) gives
\[
N_D(b)^2=\sum_S N_{D_S}(0)N_{D_{S^c}}(b).
\]
Subtract this from the identity at zero. Every nonempty contributing \(S\) leaves even column sum on its complement, so induction makes its difference nonnegative. The empty-set term gives \(N_D(0)^2-N_D(b)^2\ge N_D(0)-N_D(b)\), which rules out \(N_D(b)>N_D(0)\). Summing over overlays proves midpoint log-concavity.

Interval support needs a separate argument. Interpolate two selections to any intermediate integral aggregate height and take a vertex of the fixed-total polytope. Tight order equalities tie the unfixed values into constant subpaths. Their incidence columns must be independent at a vertex; total unimodularity and the integral residual totals then force their values to be integral, hence binary. Thus no intermediate integral height is missing. In even rank \(B\) is unimodular, so every intermediate integer Laurent exponent on a row lifts to an integral height under \(g+Bh\). The resulting rows are log-concave with interval support, hence unimodal.
