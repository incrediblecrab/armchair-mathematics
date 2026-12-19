REPORT:

**The shared-removal construction cannot beat the product for any admissible \((m,r,h)\).** Even after crediting the entire overlap, the exchange loses at least \(V_r^2\) members against the starting product. This rules out the hypothesis, not counterexamples of other forms.

The exact search found **0 wins and 0 ties** against the full product benchmark \(P\) in all 285,760 triples with \(m\le192\), \(2\le h\le r\), and \(m-2r\ge1\). At \((m,r,h)=(6,2,2)\), direct enumeration gave 16 insertions per batch, 154 removals per batch, and 36 shared removals. The final family had 244 members versus \(P=484\); its pairwise minima were exactly two common ones and two common zeros. Both proposed rays approached the product from below over the sampled values. On the denser ray at \(L=3\), the exact deficit was \(6{,}651{,}911{,}556{,}900-6{,}251{,}992{,}847{,}716=399{,}918{,}709{,}184\).

**Exact certificate for all parameters.** The key is that one batch can already be charged entirely to old members with *fewer than* \(r\) additions, leaving the shared removals untouched. To see this, write \(b_j=\binom{m-h}{j}\) and \(p=m-2r\). For fixed \(d\ge0\), the ratio \(b_{x+d}/b_x\) decreases weakly with \(x\). Thus for \(1\le i\le h\), putting \(x=r+1-i\) and using binomial symmetry gives
\[
\frac{b_{r-h+i}}{b_{r+1-i}}
=\frac{b_{x+p-1}}{b_x}
\ge \frac{b_{r+p-1}}{b_r}
=\frac{b_{r-h+1}}{b_r}.
\]
For \(0\le j\le r-h\), the same ratio rule gives \(b_{j+h-1}/b_j\ge b_r/b_{r-h+1}\). Multiplying cancels the two bounds. Summing over \(i,j\) with weight \(\binom hi\) yields
\[
I=\sum_{i=1}^h\sum_{j=0}^{r-h}\binom hi b_{r+1-i}b_j
\le (C_r-U_r)\sum_{j=0}^{r-h}b_{j+h-1}
\le (C_r-U_r)(V-V_r).
\]
Since \(N=(C_r-U_r)V\) and \(C_r-U_r\ge V_r\), this proves \(N-I\ge V_r^2\). The two-batch gain, **including** the overlap credit, therefore satisfies
\[
2(I-N)+V_r^2\le -V_r^2<0.
\]
The starting product itself is admissible, so the exchanged family is strictly smaller than \(P\) regardless of which split attains \(P\).
