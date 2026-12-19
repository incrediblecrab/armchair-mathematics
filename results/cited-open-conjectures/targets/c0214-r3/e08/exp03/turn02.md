REPORT:

**No counterexample.** The 21 strict-chain slopes for \((10+E,8,6,4,2)/(8,1)\), \(E=1,\ldots,21\), recover the predicted density exactly:
\[
H(v)=v^4(1-v)^7(1+3v+6v^2+9v^3-18v^4).
\]
Solving the rational moment system gave zero discrepancy in every coefficient through degree 20 and \(H(1/2)=1/512\). The slopes decreased strictly from \(5639/12252240\) to \(28487/20899808160\). The unused \(E=0\) moment matched the core’s chain slope, \(1/1260\). All 672 nonconstant coefficients across the 21 tested filling polynomials were strictly positive.

**Pointwise certificate.** Put \(A=v^2(1-v)^7\) and \(B=v^4(1-v)^5\). Exact root isolation of \(H(H-A)(H-B)\) found only \(0,\tfrac12,1\) on \([0,1]\). Exact signs at \(1/4\) and \(3/4\), respectively, give
\[
0<B<H<A\quad(0<v<\tfrac12),\qquad
0<A<H<B\quad(\tfrac12<v<1).
\]
All three agree at the midpoint and vanish at both endpoints. Thus the bound holds throughout, and there is no negative rational point to amplify.

The recovery determines the **entire east-arm density**, not just an interpolant for the tested slopes. To see the degree bound, fix a surjective filling of the 21-cell core with \(h\) ordered labels, with label \(r\) at \((1,10)\). Summing over the actual label values and the weakly increasing east arm gives \(\binom{E+h-r}{h-r}\binom{t+E}{h+E}\) fillings. Its slope at zero is
\[
\int_0^1 (1-v)^E\,(-1)^{h-1}\binom{h-1}{r-1}v^{r-1}(1-v)^{h-r}\,dv.
\]
The density therefore has degree at most \(h_{\max}-1=20\), so the 21 moments determine it uniquely. Its strict positivity inside \((0,1)\) proves \(S_E>0\) for every \(E\ge0\) on this core. This supports the proposed bound, not a proof of the conjecture for other cores.
