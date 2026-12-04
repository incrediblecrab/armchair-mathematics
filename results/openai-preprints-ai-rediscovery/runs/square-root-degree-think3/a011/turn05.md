REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified the disjoint-block composition law for \(G=A(g_1,\ldots,g_r)\), with \(A(x)=\sum_S a_S\prod_{i\in S}x_i\), \(p_i=\mathbb E[g_i]\), and \(L=\mathrm{singletonSum}\):
\[
\mathbb E[G]=A(p),\qquad L(G)=\sum_i\partial_iA(p)L(g_i),\qquad
\deg G\le\max_{S:a_S\ne0}\sum_{i\in S}\deg g_i
\]
with empty maximum zero. `BiasedRow.maximal_cost` verified the reverse bound for each inclusion-maximal supported \(S\) when every inner degree is positive. The final block stopped at `Subset.rfl` in `support_cost_le_degree`; replacing it with `fun _ hi => hi` supplies the needed proof of \(s\subseteq s\). The ensuing `build_degree_eq` and `sqrt_transfer` were not verified in a clean run.

Lean also verified `GateChord.dyadic_chord_splice`: at any intermediate bias on the same \(2^{-m}\) probability grid, \(k\) selector bits retain an affine lower bound on the endpoint singleton sums up to loss \(2^{-k}\max(L(f),L(g))\), with degree at most \(\max(m,\deg f,\deg g)+k\).

**The gap is the slope bound, not the degree calculation.** An undiscounted slope certificate cannot hold at every bias: the Boolean AND polynomial \(A(x,y)=(x+y+xy-1)/2\) has both slopes \(3/4\) at \(p=(1/2,1/2)\), so their sum exceeds \(\sqrt2\). This is not a counterexample to \(P\). The next positive target is the **zero-bias** certificate
\[
\sum_i|\partial_iA(0)|w_i\le
\max_{S:a_S\ne0}\sqrt{\sum_{i\in S}w_i^2}\qquad(w_i\ge0).
\]
For Boolean \(A\), taking all \(w_i=1\) would prove \(P\) with \(C=1\), without requiring the false arbitrary-bias bound.
