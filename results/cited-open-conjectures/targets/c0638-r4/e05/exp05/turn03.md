REPORT:

No counterexample. The unrestricted gap \(D=P_{n,k}^2-P_{n,k-1}P_{n,k+1}\) was strictly positive at all 15 target pairs and all 30 controls. The rectangular classes lowered the gap as predicted, but even their largest effect consumed less than \(10^{-192}\) of the gap before restoration.

Write \((X,Y,Z)=(P_{n,k-1},P_{n,k},P_{n,k+1})\). At each target size, let \(a,b\) be the exceptional weights removed from the lower and upper neighbors, respectively. The restricted gap is \(R=Y^2-(X-a)(Z-b)\), and restoring the classes costs exactly \(L=aZ+bX-ab\), so \(D=R-L\). The table gives the exact decimal orders of that loss relative to \(R\).

| Target family | \(\lfloor\log_{10}(L/R)\rfloor\), in increasing order of \(m\) | Smallest \(\lfloor10^{18}D/Y^2\rfloor\), including controls |
|---|---|---:|
| \(n=14m^2-1,\ k=14m,\ m=7,\ldots,12\) | −515, −683, −874, −1089, −1327, −1589 | 14405336889493457 at \((2014,168)\) |
| \(n=2m(m+1),\ k=2m+1,\ m=16,\ldots,24\) | −193, −217, −243, −270, −299, −330, −361, −395, −430 | 436097773169341155 at \((1199,49)\) |

The unrestricted masses came from successive differences of four exact cumulative counts \(C_{s,j}=(s!)^2[z^s]F_j(z)\), reconstructed by CRT with modulus product exceeding \((n+1)!\). The exceptional weights were sums of squared hook-length dimensions. At the first family’s \(n+1\) control, the center itself admits the rectangle \((k^m)\); its restoration **increases** the gap. At the second family’s controls, none of the three widths admits a rectangle.

For every fixed \(m\), \(D/Y^2\) increased strictly from \(n-1\) to \(n\) to \(n+1\): neither family produced a local dip. The restoration hypothesis is dead on these ranges, and the evidence favors Chen’s inequality without settling it in general.
