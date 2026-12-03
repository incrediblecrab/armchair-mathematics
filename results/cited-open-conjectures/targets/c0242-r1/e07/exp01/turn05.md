REPORT:

**No counterexample exists at \(n=8241\): the exact computation gives \(\Delta(8241)\le 3\).** Growing the center and both ends together closed the search without assuming reflection symmetry. This supports the conjecture at this size, not for all \(n\).

Normalize \(F(0)=0\) by output complementation. Deficit at least four requires all four order-\(8238\) differences \(W_s\) to vanish. Modulo \(1373\), exactly two of the 128 seven-bit masks satisfy each window: `0000000` and `1111111`. This fixes \(F(4119+s)=F(s)\) for \(0\le s\le3\).

For each subsequent prime \(p\), writing \(8238=ap+r\), I enumerated all extensions satisfying the four window equations from \((1-X^p)^a(1-X)^r\bmod p\), keeping each center assignment paired with its ends. The \(p=4073\) join left only the zero assignment on the known blocks. At \(8123\), the 46 new end bits gave **two** matches; \(8117\) reduced them to one. The largest branch had **1,224** matches at \(3889\), reduced to one at \(7759\). The final joins, \(3137\) and \(3121\), gave **47** and **one**, respectively. The sole surviving assignment was zero on
\[
[0,2260],\qquad [3121,5120],\qquad [5981,8241].
\]

**Exact closure:** If any bit is one, let \(t\) be the largest \(\min(k,8241-k)\) among selected weights, reflecting so \(F(t)=1\). Then \(t\le3120\) and \(u=8241-2t\ge2001\). In \((-1)^t(uM_0+M_1)/2\), the pair at folded weight \(t\) contributes \(u\binom{8241}{t}\). At folded weight \(t-j\), the contribution is
\[
(-1)^j\binom{8241}{t-j}\big[(u+j)F(t-j)+jF(8241-t+j)\big].
\]
Only odd \(j\) can cancel the leading term. Since each successive binomial ratio is at most \(3120/5122=120/197\), the fraction they can cancel is at most
\[
\sum_{\substack{j\ge1\\j\ \mathrm{odd}}}
\left(1+\frac{2j}{2001}\right)\left(\frac{120}{197}\right)^j
=\frac{385716756760}{397398120427}<1.
\]
Thus \(M_0\) and \(M_1\) cannot both vanish for any nonzero completion. Only the constant profiles remain.
