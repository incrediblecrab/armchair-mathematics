REPORT:

**Neither nonsingular-line action of \(\Omega_{2m+1}(3)\) gives a counterexample.** The smallest proportion computed for \(2\le m\le7\) was \(19/45\), at \(m=2\) and norm \(1\). For every \(m\ge5\), the mixed moments certify the stronger uniform bound
\[
\delta_t\ge \frac{1973}{5120}>\frac{31}{88}>\frac{89}{325}
\qquad(t=1,2).
\]
This excludes the family, not a counterexample elsewhere to Question 2.24.

**Exact counts.** Take \(Q(x)=\sum_i x_i^2\) over \(\mathbb F_3\). A line of norm \(t\) is fixed exactly when one of \(E_\pm=\ker(g\mp I)\) contains a vector of norm \(t\). Triangular inversion of the joint subspace counts gave the following derangement numerators \(D_t\), with common denominator \(\lvert G\rvert=\tfrac12 3^{m^2}\prod_{i=1}^m(3^{2i}-1)\). Both proportions are near \(0.4514\) by \(m=5\).

| \(m\) | \(D_1\) | \(D_2\) |
|---:|---:|---:|
| 2 | 10944 | 12860 |
| 3 | 2061362016 | 2102098752 |
| 4 | 29692299772730880 | 29690353307714832 |
| 5 | 34515017357593591674400896 | 34514668520229134494401408 |
| 6 | 3249331590320239717556145703531017216 | 3249331435699117832932050274825498560 |
| 7 | 24778088735108347660628092954994970945704315426304 | 24778088746191309476988249978768351699192645777408 |

**Certificate for all \(m\ge5\).** Put \(X=|E_+|\), \(Z=|E_-|-1\), let \(S\) count nonzero vectors in \(E_+\) of norm different from \(t\), and set \(T=S(X-3)\). The exact frame averages are
\[
\mathbb E(S,SZ,T,TZ,TZ(Z-2))=(2,6,18,54,486).
\]
These are independent of \(m\), not extrapolated from the table. Each statistic counts independent labelled eigenvectors with prescribed signs. Opposite signs force zero cross-pairings. The first positive vector has two allowed norms; a second positive vector adds two free Gram entries. One negative vector contributes three possible Gram forms, and an ordered pair contributes \(3^3\). Each admissible Gram form contributes exactly one to the average: at most four vectors are needed, their form embeds in four hyperbolic planes, and a fifth plane allows determinant and spinor norm to be adjusted independently in Witt extension.

Let \(C=\mathbf1_{\{Z=0\}}\). The dimensions of \(E_+\) and \(E_-\) are respectively odd and even: non-\(\pm1\) eigenvalues pair reciprocally, the determinant is one, and even-sized Jordan blocks at each sign occur in pairs. Thus \(X=3\) or \(X\ge27\), and \(Z\in\{0,8,80,728,\ldots\}\). On \(C=1\), if \(X=3\) then \(S/2\) tests whether the only eigenline has the wrong norm; if \(X\ge27\) then \(S/2-T/48\le0\). Hence
\[
\mathbf1_{\rm derangement}\ge C(S/2-T/48).
\]

The gap between \(8\) and \(80\) sharpens the proposed Cauchy–Schwarz estimate. On the exact support of \(Z\),
\[
1-Z/8\le C\le (Z-8)(Z-80)/640.
\]
Under weighting by \(T/18\), the frame averages give \(\mathbb E_T Z=3\) and \(\mathbb E_T Z^2=33\). Consequently \(\mathbb E[SC]\ge2-6/8\) and \(\mathbb E_T C\le(33-88\cdot3+640)/640=409/640\). Substitution gives
\[
\delta_t\ge\frac{2-6/8}{2}-\frac{18}{48}\frac{409}{640}
=\frac{1973}{5120}.
\]
