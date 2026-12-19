REPORT:

**No counterexample.** At \(\rho=3\), the exact raw \(A\)-interval on the skew polygon’s dictionary rail contacts is
\[
[1/2,4]\supsetneq[19/6,389/120].
\]
Both dictionary endpoints satisfy force balance, not just the moment equations. Thus **every matched-scale skew ladder at these parameters attains the same capacity as the dictionary**, regardless of column count. The staggered variant also showed containment throughout the tested parameter range.

**Skew certificate.** Write \(z=(t+6)/3\), \(c=4/3\), \(d=17/6\). To label both experiments, set
\[
P(z)=(-3+2z,-3+z),\qquad M_k(z)=(-3+kz,-3+2kz).
\]
Sites \(0,1,2,3\) are \(P(c),P(d),M_k(c),M_k(d)\); sites \(4,5,6\) are the axis crossings \((0,-3/2),(-3/2,0),(0,3)\) when present. The skew polygon has \(k=1\).

The product \((3-u+2v)(3-v+2u)\) is nonnegative on the polygon. Its expectation is \(9-2(A+B)\), and it vanishes on both rails. Hence \(A+B\le9/2\), with equality for every rail design. For the lower endpoint, take
\[
G=(u+1/6)(u-2v-3).
\]
It is zero on \(P(z)\) and equals \(3z(d-z)\ge0\) on \(M_1(z)\). Since \(E[u]=E[v]=E[uv]=0\), this gives \(E[G]=A-1/2\ge0\). Swapping \(u,v\) gives \(B\ge1/2\), hence \(A\le4\). These inequalities cover **all** rail contacts, including the irrational leaf roots.

The following exact solutions of (2.1) attain the bounds. Masses and conductances follow the listed orders; unlisted conductances are zero.

| \(A\) | Sites | Masses | Edges | Conductances |
|---|---|---|---|---|
| \(1/2\) | \(0,1,3,4\) | \(1/3,13/204,6/17,1/4\) | \(01,03,13,14,34\) | \(22/1377,58/153,143/5202,9/544,9/34\) |
| \(4\) | \(1,2,3,5\) | \(6/17,1/3,13/204,1/4\) | \(12,13,15,23,35\) | \(14/153,325/5202,3/34,146/1377,3/544\) |

Mixing gives \((A,B)=(a,9/2-a)\) for every \(a\in[1/2,4]\). Scaling the vertical coordinate by \(\lambda\), where \(\lambda^2=a/(9/2-a)\), transports both (2.1) and the dictionary and makes the moments equal to \(a\). The polygon-wide bound \(A+B\le9/2\) in raw coordinates prevents any design from beating \(a\). Thus \(s_W=L_S=a\) on each of these scaled polygons.

**Staggered test.** I used the asymmetric rails \(P,M_k\) above with \(1/2\le k\le2\). Let \(r_1<r_2<r_3\) be the roots of \(272k^3-973k^2+1075k-362\). The bounded column laws exist on \([r_1,r_2]\cup[r_3,2]\), with a degenerate law at \(2\). Their two extremal raw moments are
\[
A_-=-\frac{(k-2)(16k^2-125k+261)}{2(16k^3-53k^2+32k+29)},\qquad
A_+=\frac{(k-2)(544k^2+43k-198)}{2(68k^3-205k^2+55k+22)}.
\]
For example, at \(k=3/4\) the ladder interval is \([3525/958,15/4]\), bracketed by dictionary designs with \(A=24/7\) and \(A=4\).

The table gives reproducible dictionary brackets for the whole parameter test. On each listed edge set, solve (2.1) and mass normalization on its incident sites. I checked the resulting rational functions for nonnegativity and for \(A\le A_-\) or \(A\ge A_+\) by exact polynomial root isolation, including the cut points. These are **brackets**, not claims of sharp dictionary extrema for \(k\ne1\).

| Bound | Parameter interval | Edges |
|---|---|---|
| Lower | \([r_1,h]\) | \(01,02,03,13,23\) |
| Lower | \((h,232/221]\) | \(01,03,13,14,34\) |
| Lower | \((232/221,18/17]\) | \(03,05,13,14,34,35\) |
| Lower | \((18/17,r_2]\cup[r_3,2]\) | \(46\) |
| Upper | \([r_1,j]\) | \(12,13,15,23,35\) |
| Upper | \((j,w]\) | \(02,03,12,13,23\) |
| Upper | \((w,r_2]\cup[r_3,2]\) | \(01,02,03,12,13\) |

Here \(h,j\) are the larger roots of \(51k^2-74k+24\) and \(44k^2-75k+30\), respectively; \(w\) is the root in \((1.147,1.148)\) of \(16252k^4-78075k^3+126797k^2-83250k+18360\). Vertices and axis crossings alone suffice to bracket both extremal walks. This rules out the tested ladder mechanism, not a counterexample to \(\Sigma\) on other polygons.
