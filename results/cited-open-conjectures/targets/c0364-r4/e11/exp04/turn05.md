REPORT: No counterexample. The proposed split-hive test is exhausted for the regenerated rank-eight summands: **every matched pair gives exactly 6 distinct sums at \(M=2\) and 10 at \(M=3\)**, never the 7 or 11 needed. This covered 439,244 normalized coefficient-two summands and 217,853,414 distinct unordered pairs in 1,323 matched displacement classes, before filtering for \(c(x+y)=3\).

The obstruction persists at **every scale**. Each observed displacement \(U\), oriented from the lower hive \(A\), is a nonzero \(0/1\) indicator vanishing on the boundary. Let \(L_m\) denote piecewise-linear interpolation onto the \(m\)-refined grid, multiplied by \(m\), and put \(T=L_m(U)\). The repeated summand hives are precisely
\[
L_m(A)+\min(k,T),\qquad 0\le k\le m.
\]
Indeed, each is the minimum of the two concave functions \(L_m(A)+k\) and \(L_m(A+U)\). Because \(U\) is binary, the cut \(T=k\) follows refined grid edges in every coarse triangle it crosses. These are therefore integral hives with the required boundary; coefficient-two stretching after conjugation makes the list exhaustive. Matched summands have the same \(T\). Their pair-sum offsets are \(\min(i,T)+\min(j,T)\), and their successive differences across levels \(t=1,\ldots,m\) are \(\mathbf1_{t\le i}+\mathbf1_{t\le j}\). All levels occur, so the offset recovers the unordered pair \(\{i,j\}\). Thus there are exactly \(\binom{m+2}{2}\) split sums.

As a base-count check, exhaustive LR enumeration on 4,224 distinct conjugate targets of rank greater than eight found 2,000 with coefficient three and 2,224 with at least four. One reproducible base-three pair, with trailing zeros omitted, is
\[
\begin{aligned}
x&=((4,4,4,4,1,1),(4,4,4,3,2),(6,6,5,4,4,4,3,3)),\\
y&=((4,4,4,4,2,1),(4,4,4,3,3),(7,7,5,4,4,4,3,3)).
\end{aligned}
\]
For \(B=(x+y)'\), independent enumeration of the **full** hive fibers gave \(H_B(1),H_B(2),H_B(3)=3,6,10\). Tight rhombus equalities certified real dimension two, so \(H_B(0)=1,H_B(1)=3,H_B(2)=6\) determine the triangular stretching polynomial for this example.

For every base-three target in the matched family, the split sums rule out the linear law. A counterexample here would require a **nonsplitting hive** beyond the triangular count; the pair-sum test cannot detect one.
