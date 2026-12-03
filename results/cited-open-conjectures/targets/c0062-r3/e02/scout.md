I don’t know a counterexample from the pre-paper literature. Classical Macdonald and Kostka–Foulkes formulas do sharpen the proposed tests: **degree 160 covers the entire polynomial for all four repeated-row tests**, and **one \(k=25\) computation per pair covers the proposed upper band for every \(k\ge25\)**. These are deductions from the formulas, not reported scans.

**Upper band.** Write \(B_\lambda(t)=J_\lambda(t^k,t)/(1-t)^{|\lambda|}\), \(C_{\lambda\mu}(t)=[P_\mu(t)]B_\lambda(t)\), and \(a_{\lambda\nu}(t)=[s_\nu]B_\lambda(t)\). Put \(U=k n(\lambda')+n(\mu)\), where \(n(\alpha)=\sum_i(i-1)\alpha_i\). Parameter inversion and the Schur-to-Hall–Littlewood transition give
\[
t^U C_{\lambda\mu}(t^{-1})
=\sum_{\mu\le\nu\le\lambda}
a_{\lambda\nu}(t)\,t^{n(\nu)-n(\lambda)}
\underbrace{t^{n(\mu)-n(\nu)}K_{\nu\mu}(t^{-1})}_{\text{reversed Kostka–Foulkes polynomial}} .
\]
The classical Kostka–Foulkes degree and monicity theorem makes the underbraced factor a polynomial with constant term \(1\); Lascoux–Schützenberger charge computes it. For \(\nu<\lambda\), the explicit power of \(t\) is strictly positive. Since \(a_{\lambda\lambda}(0)=1\), this proves **\([t^U]C_{\lambda\mu}=1\) and no higher term occurs** for every dominated \(\mu\). Polynomiality here does not require the positivity conjecture: polynomiality of \(J_\lambda\) leaves only a possible pole at \(1\), and the finite Jack limit of \(P_\lambda(t^k,t)\) times the normalized hook product rules out that pole. The Hall–Littlewood basis change is unitriangular over \(\mathbb Z[t]\).

Moreover, replacing \(B_\lambda(t)\) by \(J_\lambda(0,t)/(1-t)^{|\lambda|}\) changes each \(a_{\lambda\nu}\) by \(O(t^k)\). **No precision is lost** in the displayed sum, because every multiplier is polynomial. Thus the reversed coefficients at \(h=0,\ldots,24\) stabilize for \(k\ge25\), even when \(n(\lambda)>0\). Terms with \(n(\nu)-n(\lambda)>24\) can be skipped.

**Repeated middle rows.** For the first pair, \(U=27k+20\), giving degrees \(74,101\); for the second, \(U=42k+33\), giving \(117,159\). These are proved endpoints, not observed ones. An independent check on Pieri subtraction is Macdonald’s horizontal-strip tableau formula (*Symmetric Functions and Hall Polynomials*, Ch. VI), followed by Hall–Littlewood coefficient extraction in five variables:
\[
[x^\mu]\;B_\lambda(x_1,\ldots,x_5;t)
\prod_{i<j}\frac{1-x_j/x_i}{1-tx_j/x_i},
\]
expanding in \(x_j/x_i\) for \(i<j\). This computes the requested coordinate directly, without inverting the Pieri matrix.

**Tall four-column family.** The classical rectangle-complement symmetry gives a smaller equivalent computation. In four variables put \(\gamma^c_i=m+2-\gamma_{5-i}\). Multiplication by \((x_1x_2x_3x_4)^{m+2}\) after \(x_i\mapsto x_i^{-1}\) takes \(P_\gamma\) to \(P_{\gamma^c}\), including at the \(q\)-Whittaker specialization. Hence the proposed rational coordinate is exactly
\[
r=[P_{(m-2,5,3,2)}(t,t^k)]\,W_{(m+2,4,2)}(t).
\]
This reduces degree \(3m\) to \(m+8\), namely \(15,16,18\) for the suggested parameters. Ordinary interlacing branching computes the \(W\)-side with Gaussian binomial weights. Complementation preserves **\(r\)**, not the integral normalization: the sign test must still multiply by the hook product for the **original** \(\rho'\). None of these reductions establishes the sign of an interior coefficient.
