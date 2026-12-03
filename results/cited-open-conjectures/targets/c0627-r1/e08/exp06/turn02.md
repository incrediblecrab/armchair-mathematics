REPORT:

All 4,096 lifts admit the **same 52-term zero sum**, using only heavy types. This family gives no counterexample to Conjecture 1.1.

**Certificate.** Take \(D=\{0,2,\ldots,30\}\) and \(Y=H\setminus\{4,8,20,28,42,46,48\}\). Select \(\mathbf1_D(x)+2\mathbf1_Y(x)\) copies of each \(g_x\). This respects every cap and selects \(16+2\cdot18=52\) terms. The ordinary coordinate sums before twisting, in coefficient-bit order, are
\[
(0,28,24,24,20,12,\;28,28,24,32,28,20).
\]
Every entry is divisible by four. In the specified field, \(\sum_{x\in D}x^5=\sum_{x\in D}x^7=0\). Thus the twist contributes zero modulo four for every \((\lambda,\mu)\): the doubled copies contribute nothing, and the twist bits on \(D\) sum evenly in every coordinate.

The exact search found that 4,094 of the 8,191 nonempty even masks with all four power sums zero admit a completion, giving **3,711,902 multiplicity profiles** valid for every lift. For the displayed \(D\) alone, the 216 completing choices of \(Y\) contribute exactly **380,870,424 indexed witnesses** to \(N_{52}\), a lower bound rather than the full count. Although \(N_4=0\) and an all-even selection stops at 50 terms, neither obstruction prevents a 52-term zero sum.
