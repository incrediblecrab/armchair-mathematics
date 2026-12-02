REPORT:

**No counterexample in the 80 tested triples.** For every \(7\le r\le16\), with \((q,u)\in\{(3,1),(3,2),(5,1),(5,2),(7,1),(7,3),(11,1),(11,2)\}\), the exact square-free Sturm certificate was
\[
\bigl(\deg\operatorname{sqf}(H^*),\,V(-\infty),\,V(0),\,V(+\infty)\bigr)
=(r-1,r-1,0,0).
\]
Since \(\deg H^*=r-1\) and \(H^*(0)>0\), **every zero is simple and strictly negative**. There were 60 distinct polynomials: the two determinant classes agreed in every odd rank and differed in every even rank. This rules out the proposed grid, not a counterexample elsewhere.

**Exact polynomial examples.** Entries are ascending coefficients through the center; the rest are determined by \(h_i=h_{r-1-i}\).

| \((q,r,u)\) | Coefficients through center | Real zeros |
|---|---|---:|
| \((3,7,1)\), \((3,7,2)\) | \(1305750537,\ 15277363101,\ 56686589505,\ 86107954842\) | 6 |
| \((3,8,1)\) | \(3002121369261,\ 40359032957583,\ 186762310957485,\ 386144182204407\) | 7 |
| \((3,8,2)\) | \(2719691832780,\ 36876334085451,\ 171463692190293,\ 355272531263964\) | 7 |

For the full grid, let \(B_{UV}\) count ambient hyperplanes of type \(V\) in type \(U\). At codimension \(j\), I computed \(N_{UV}=(B^j)_{UV}/\prod_{i=1}^j[i]_q\), where \([i]_q=(q^i-1)/(q-1)\). **Before filtering**, all 3,128 row sums per field matched their Gaussian binomials. Only then did I retain the isotropic-spanned types. On those types the integer polynomials were computed from \(H^*=A^{-1}T\) by
\[
C_0=1,\qquad
C_U=-\sum_{\dim V<\dim U}N_{UV}C_V(-1)^j(1+x+\cdots+x^j),\qquad
H^*_U=\sum_{\dim V\le\dim U}N_{UV}C_V(-x)^j,
\quad j=\dim U-\dim V.
\]
An independent computation using orthogonal-group orbit counts and the Möbius chain formula reproduced all 80 coefficient rows. Their SHA-256, with triples sorted and each row encoded as `q,r,u:h0,h1,...,hd` followed by a newline, is `6e581db94efd2dd115b55848e60e1980dbfdecc24494d38eb66973e6c0ef80b1`.

There is also a sign-change check independent of Sturm: in every case the mesh \(1/19\) separates all roots in \((-1,0)\). For \((3,7,1)\), the cells are \((-4,-3)/19,\ (-7,-6)/19,\ (-14,-13)/19\); their reciprocals account for the other three roots.
