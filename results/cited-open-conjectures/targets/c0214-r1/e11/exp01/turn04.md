REPORT:

**The ordering hypothesis is false.** The smallest obstruction has eight cells: take \(\lambda=(4,3,1)\), \(\mu=\varnothing\), and mark \(e=(1,4)\). The maximal boundary has exactly two eligible corners, \(a=(2,4)\) and \(b=(3,3)\). Whichever corner comes first, the second increment is negative throughout \(1/2<x<1\).

Write \(y=1-x\). Computing the deletion kernels from the marked order-ideal zeta matrix gives:

| Order | Second increment | Value at \(x=3/4\) |
|---|---|---:|
| \(a,b\) | \(K_{P-b}-K_{P-\{a,b\}}=x^3y^2(1-2x)\) | \(-27/2048\) |
| \(b,a\) | \(K_{P-a}-K_{P-\{a,b\}}=x^3y(1-2x)\) | \(-27/512\) |

The obstruction is to **individual increments**, not their sum: \(D_{\max}=x^3y^2(5-2x)\ge0\) on \([0,1]\).

The exhaustive search found no obstruction among the 244 translation-normalized connected cores with fewer than eight cells. Among the 321 eight-cell cores, the only other obstruction was the minimal boundary of \((4,3,2,1)/(2)\): for \(a=(1,3)\), \(b=(2,2)\), the two orders give the same respective negative values at \(x=1/4\). Through outer width nine, 25,852 boundaries failed both geometric orders; subset DP rescued none.

**Neither shape refutes the paper’s conjecture.** Both have strict-chain counts \((1,12,56,136,189,152,66,12)\). Summing \(c_k\binom tk\) gives the same filling polynomial for both:
\[
|\mathrm{ShPP}_{\lambda/\mu}(t-1)|
=\frac{t(t+1)(t+2)^2(t+3)(t+4)(3t^2+12t+13)}{10080}.
\]
Every coefficient is nonnegative. The ordering strategy is ruled out; the skew-shape conjecture remains unresolved.
