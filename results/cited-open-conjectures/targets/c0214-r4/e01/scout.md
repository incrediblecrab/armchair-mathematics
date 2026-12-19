**The trimmed-staircase family cannot give a counterexample, for any \(N\ge 3\).** I do not know a pre-paper result that settles arbitrary skew shifted shapes. For the compact-shape and long-row searches, Stanley’s \(P\)-partition theory gives independent exact tests.

**Trimmed staircases: symmetric plane partitions and finite differences.** Write \(\Delta G(t)=G(t)-G(t-1)\). Deleting a unique maximum applies \(\Delta\): the difference counts fillings in which that maximum has the largest allowed value, and deleting it leaves an unrestricted filling. Reversing the values gives the same rule for a unique minimum. Thus the two proposed counts are \(\Delta^3F_N\) and \(\Delta^4F_N\).

MacMahon’s symmetric plane-partition product gives
\[
360F_3=t(t+1)(t+2)^2(t+3)(t+4).
\]
Direct differencing gives coefficientwise nonnegativity for \(\Delta^jF_3\), \(0\le j\le4\), with \(\Delta^3F_3=t(t+1)(2t+1)/6\) and \(\Delta^4F_3=t^2\). The useful induction rule is
\[
\Delta^j((t+a)G)=(t+a-j)\Delta^jG+j\Delta^{j-1}G\qquad(j\ge1).
\]
Hence multiplying by \(t+a\) with \(a\ge4\) preserves nonnegativity in all five orders. Up to positive denominators, **every** factor added between \(F_3\) and \(F_N\) has this form except \(t+3\) from \((i,j)=(1,4)\). Insert that factor first. Only order four needs checking, and it gives
\[
\Delta^4((t+3)F_3)=(t-1)t^2+4\Delta^3F_3
=\frac{7t^3+3t^2+2t}{3}.
\]
This rules out the entire family, not just the proposed finite range.

**Compact shapes: a descent certificate.** Give the \(m>0\) cells any natural labeling, meaning labels increase along the poset. Let \(A_d\) count linear extensions whose label word has \(d\) descents. Stanley’s fundamental theorem of \(P\)-partitions gives the count with \(t\) allowed values as \(\sum_d A_d\binom{t+m-1-d}{m}\). Consequently
\[
[t]\,|\mathrm{ShPP}_{\lambda/\mu}(t-1)|
=\frac1m\sum_{d=0}^{m-1}\frac{(-1)^d A_d}{\binom{m-1}{d}}.
\]
The integer descent histogram therefore checks a candidate hit independently of the incidence-matrix logarithm. A useful negative control is the poset with four incomparable elements below one maximum: its count is \(\sum_{y=1}^t y^4\), with linear coefficient \(-1/30\). It is **not** a shifted-shape counterexample: a cell can have at most two lower covers.

**Long rows: refine the same enumeration at the attachment cell.** In a linear extension of the \(n\)-cell core, let its top-right cell occupy position \(p\). Let \(d_-\) count descents at positions \(i<p\), and \(d_+\) those at \(i\ge p\). Fixing the cell’s value to \(y\in\{0,\ldots,t-1\}\) splits the weakly increasing value sequence at \(p\). Stars and bars on the two sides gives this extension’s contribution to \(H_t(y)\):
\[
\binom{y+p-1-d_-}{p-1}
\binom{t-1-y+n-p-d_+}{n-p}.
\]
Thus one integer histogram of \((p,d_-,d_+)\) per core suffices for **every** arm length. It also checks the forbidden-row subtraction independently of the proposed forward/backward ideal-chain computation.
