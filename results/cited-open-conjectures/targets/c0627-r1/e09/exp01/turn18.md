REPORT:

**The even-witness hypothesis holds for both \(b=34\) and \(b=35\).** Every length-186 cap matrix on 18 occupied cells of the specified \(A\times A\) grid admits a 96-term zero-sum subsequence with every selected count even. The same witness survives every cellwise twist \(g\mapsto g+8W_g\). This rules out the entire tested family as a source of counterexamples; it does not settle Conjecture 1.1 elsewhere.

| \(b\) | Labeled \((\mathrm{support},B)\) assignments | Distinct length-186 cap matrices | Without an even witness |
|---:|---:|---:|---:|
| 34 | 951,176,047,941,900 | 5,634,898,217,827,728,300 | 0 |
| 35 | 683,125,036,981,200 | 634,191,891,500,711,491,200 | 0 |

The computation worked with half-counts \(Y\): it suffices that \(\sum Y_i=48\), \(\sum Y_i g_i=0\bmod 8\), and \(Y_i\le\lfloor M_i/2\rfloor\). Monotonicity reduced the tests to two decremented cells at \(b=34\) and four at \(b=35\). The search combined integral row–column flow with exact parity certificates on indexed residual subsets. The last 616 symmetry representatives, accounting for 38,124 labeled sets \(H=\{B\ge2\}\), all closed by flow **even after decrementing every positive-core cell at once**. Thus none of the earlier misses from restricted tests survived.

For an explicit certificate, here is one \(b=34\) matrix and its selected counts, in the stated order of \(A\):
\[
M=\begin{pmatrix}
7&15&15&7&13\\15&7&7&7&13\\15&7&15&7&7\\7&0&0&0&0\\11&11&0&0&0
\end{pmatrix},
\qquad
X=\begin{pmatrix}
0&2&2&0&12\\10&4&4&2&12\\12&4&12&0&4\\0&0&0&0&0\\8&8&0&0&0
\end{pmatrix}.
\]
Here \(X\le M\), \(\sum X_i=96\), and the six integer coordinate sums are \((48,48,80,48,48,64)\), all divisible by 16. This profile alone contributes exactly \(\prod_i\binom{M_i}{X_i}=993{,}808{,}687{,}420{,}446{,}778{,}740{,}234{,}375\) indexed subsequences to \(N_{96}\). Every \(X_i\) is even, so each twist contribution \(8X_iW_i\) vanishes modulo 16.
