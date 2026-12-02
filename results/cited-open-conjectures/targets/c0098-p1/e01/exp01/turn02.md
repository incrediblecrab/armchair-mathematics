REPORT:

There is no counterexample: the supplied lemmas imply the stronger bound \(p+2\). The exact computation attains it at \(p=7\) and \(p=13\). At \(p=11\), the centrally symmetric family has minimum **17**, four above that bound.

Each witness below starts with \(\{0,\pm e_1,\pm e_2,\pm e_3\}\), so its affine frame determinant is \(1\).

| \(p\) | Normalized configurations tested | Extra points in witness | Directions |
|---:|---:|---|---:|
| 7 | 1 (exhaustive) | None | 9 |
| 11 | \(\binom{662}{2}=218{,}791\) (exhaustive) | \(\pm2e_3,\ \pm3e_3\) | 17 |
| 13 | 1 (sharpness control) | \(\pm5e_i\) for \(i=1,2,3\) | 15 |

The searches at 7 and 11 cover every nonplanar centrally symmetric set up to a change of coordinates: translate its center to zero and send three independent antipodal representatives to \(e_1,e_2,e_3\). At 11, exactly **516** normalized configurations attained 17.

**Direction certificates.** Normalizing every unordered point-pair difference by its first nonzero coordinate gives the three axes in every row. At 7 and 13, the remaining directions are exactly \([e_i+t e_j]\) for \(i<j\), with \(t\in\{\pm1\}\) at 7 and \(t\in\{\pm1,\pm5\}\) at 13. At 11 they are exactly \([e_1\pm e_2]\) and \([e_i+t e_3]\) for \(i=1,2\), \(t\in\{\pm1,\pm2,\pm3\}\), giving \(3+2+12=17\).

**Why the bound holds beyond the search.** Translate any nonplanar \(A\) to contain zero. By Lemma 7.2 its first nonzero moment \(M_r\) has \(1\le r\le p-2\). Let \(G(X)=\prod_{[v]}(v\cdot X)\), with one factor per determined direction, and write \(d=\deg G\). Whenever \(G(u)\ne0\), the projection \(a\mapsto a\cdot u\) is bijective, so \(M_r(u)=\sum_{t\in\mathbb F_p}t^r=0\). Thus \(M_rG\) vanishes at every rational point but is a nonzero polynomial.

If \(d\le p+1\), the vanishing ideal (7.17) expresses \(M_rG=\det(X^{[p]},X,U)\) with \(U\) homogeneous of degree \(r+d-p-1\le r\) (negative degree is already impossible). For each factor \(v\cdot X\), substitute \(X=Ys+Zt\) using a rational basis \(s,t\) of \(v^\perp\). The determinant becomes \((Y^pZ-YZ^p)\det(s,t,U(Ys+Zt))=0\) as a polynomial. The first factor is nonzero, so \(v\cdot X\mid v\cdot U\). Lemma 7.3 now forces \(U=qX\), making the determinant zero identically—a contradiction. Hence \(d\ge p+2\).
