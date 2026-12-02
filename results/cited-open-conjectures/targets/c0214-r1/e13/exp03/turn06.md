REPORT:

**No counterexample was found.** For all 768 new complementary cuts at widths 18 and 20, the determinant subtotal \(S\) was strictly **negative**, while its target \(T=[t]\Omega_Q\) was positive. Thus the linear coefficient \([t]\Omega_P=T-S\) exceeded the target in every case. Exact interpolation also found that all 28,928 positive-degree coefficients of these 768 polynomials were strictly positive. Widths 14 and 16 were omitted as previously checked.

| \(k\) | Cuts | Target \(T\) | Largest subtotal \(S\) | Smallest linear coefficient \(T-S\) |
|---:|---:|---:|---:|---:|
| 8 | 256 | \(1/923780\) | \(-4471387/4512611027925\) | \(2201489/1061790830100\) |
| 9 | 512 | \(1/3879876\) | \(-158705269/667866432132900\) | \(23631521/47704745152350\) |

Both minima were unique and occurred at the all-odd choice \(\mu=(2k-1,2k-3,\ldots,1)\), with \(\lambda=(2k+2,2k+1,2k,2k-2,\ldots,2)\). Independent strict-chain counts on \(P\) reproduced both displayed linear coefficients via \(\sum_{j\ge1}(-1)^{j-1}c_j/j\). For the width-18 minimizer, summing all 31,520 individual determinant products at 44 interpolation nodes also reproduced the displayed subtotal exactly.

**The overshoot test fails throughout this paired family, not just at the tested widths.** Let \(r\) be the number of consecutive odd choices in \(\mu\), starting with the pair \(\{1,2\}\). At \(t=0\), fixed determinant column \(j\) has a \(1\) in row \(j+1\), a \(2\) in row \(j+2\) if \(\mu_j\) is odd, and zeros elsewhere. Expanding these columns leaves two-by-two minors, so the subtotal depends only on \(r\). With \(T=1/((2k+3)\binom{2k+2}{k+1})\), their Bernoulli evaluations give
\[
S_0=-T,\qquad
S_{r+1}-S_r=\frac{2^{r+1}}{s(s+1)\binom{2s+1}{s}},
\qquad s=k+r+2.
\]
The evaluation uses
\[
\mathcal B\!\left(\binom{z+i}{d}\binom{z+j}{e}\right)
=\frac{(-1)^{d-i+e-j}}{(d+e+1)\binom{d+e}{d-i+j}}
\quad(0\le i\le d,\;0\le j\le e).
\]
The first increment is \(T/(2k+5)\), and each successive increment is only \(s/(2s+3)<1/2\) times the preceding one. Consequently even the **largest** subtotal satisfies \(S_k<-T+2T/(2k+5)<0\). This rules out a linear-coefficient witness by the proposed mechanism; it does not settle the unrestricted conjecture.
