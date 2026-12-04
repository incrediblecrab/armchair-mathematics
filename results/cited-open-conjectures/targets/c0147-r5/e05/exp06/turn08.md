REPORT:

**No counterexample.** At \(k=2\), all three four-row seeds are positive in every degree of their support. The proposed three-row family is also **coefficientwise nonnegative for every \(m\ge9\)**, not just for the parameters tested individually. This rules out the specified family as a source of counterexamples; it does not prove Haglund’s conjecture in general.

Write \(F=[s_\lambda]J_\mu(x;q,q^2)/(1-q)^{|\mu|}\). The seed results are:

| \(\mu\) | \(\lambda\) | Surviving matchings | Exact support | Middle coefficient |
|---|---|---:|---|---:|
| \((7,6,3,2)\) | \((4,4,3,3,3,1)\) | 6 | \(5\)–\(89\) | \([q^{47}]F=48765926204\) |
| \((7,6,5,2)\) | \((5,5,4,4,2)\) | 9 | \(4\)–\(107\) | \([q^{55}]F=6470773052631\) |
| \((8,6,4,3)\) | \((5,4,3,3,3,3)\) | 6 | \(6\)–\(113\) | \([q^{59}]F=11803958056750\) |

All **297 occupied coefficients** were independently recovered from (2.1): at \(t=q^2\) the power-sum norms are \(z_\rho\prod_i(1+q^{\rho_i})^{-1}\). Imposing Schur-triangular orthogonality degree by degree and multiplying by the cell product in (1.1) agreed with matching extraction throughout.

For \(\mu=(2m-2,m+6,m-4)\), \(\lambda=(m+5,m+1,m-1,m-5)\), the exact support is
\[
m-2\ \le d\le\ D-(m-2),\qquad D=3m^2+6m+24.
\]
Full coefficient arrays were computed for \(9\le m\le20\). At \(m=9\), direct Schur alternant extraction agreed with the four-matching sum in **every degree \(0\) through \(160\)**, with
\[
[q^{160}]F=8059086394234418168799686519453.
\]

**Certificate for the infinite tail.** Write \([a]=(1-q^a)/(1-q)\), \(h=m-13\ge0\), and let \(C\) be the product of \([\operatorname{arm}+2\operatorname{leg}+1]\) over \(\mu\), omitting cells \((1,m-4),(2,m-4),(3,2)\). The four matchings, after removing the determinant power, give 14 horizontal-strip branches of \(P_{(m+2,10)}\). Their sum simplifies exactly to
\[
F=q^{m-2}C\sum_{j=0}^4 B_j(q)\,q^{(4-j)h}[h]^j.
\]
For \(j=0,\ldots,4\), the pairs **(degree of \(B_j\), smallest coefficient from degree zero through that degree)** are
\[
(68,3),\quad(65,3),\quad(52,4),\quad(37,3),\quad(12,3).
\]
Thus every summand is nonnegative. For \(h>0\) their supports before the common factor all contain degree \(4h\), so there are no gaps; at \(h=0\) only \(B_0\) contributes.

To reproduce the certificate, put \(L(u)=1-Zq^{13+u}\). Use the four tuples \((\sigma,b,c,u,v,k)\)
\[
(1,10,1,9,2,8),\quad(-1,10,4,9,5,5),\quad
(-1,9,2,10,1,8),\quad(1,9,5,10,4,5).
\]
The branch numerator is
\[
K(q,Z)=q^{-3}\sum_{\rm tuples}\sigma[k]
\sum_{\substack{i+j=c\\i,j\ge0,\ b\ge10-j}}
[i+1][j+1][11-j][b-9+j]\,
\frac{L(u)L(v)L(-7-i)L(-5+j)L(5-i)L(3-i-b)}
     {L(-5-i+j)L(-7-i+j)}.
\]
Exact cancellation gives \(K=\sum_{i=0}^4 P_i(q)Z^i\). The five polynomials above are obtained by exact division:
\[
B_j(q)=\frac{\sum_{i=0}^{4-j}\binom{4-i}{j}P_i(q)}{(1-q)^{4-j}}.
\]
This certifies positivity after substituting \(Z=q^h\), rather than extrapolating from the finite search.
