REPORT: No counterexample exists in the tested slice. For all seven exterior pairs \(X\) with the translated matching, both \(c_K\in\{0,1\}\), and every \(3\le h\le8\), the minimum of \(Q=-\chi_M([L_D^{-1}])\) among big and nef tables is **exactly zero**. This rules out the proposed hypothesis, not a counterexample elsewhere.

The \(\mathrm{PGL}_2(\mathbb F_{25})\)-orbit gave 130 six-point planes, with every triple in exactly one plane. The branch \(c_K=1\) fails nefness for every \(X\). In five cases \(T,X,K\) are disjoint and demand \(h+3\) from empty-flag mass \(h+2\). In the other two, \(X\) and \(K\) share a point \(p\) and span a plane \(H\) meeting \(T\) in at most one point. The interval \([p,H]\) forces \(b_H\ge3\), while \([T\cap H,E]\) forces \(b_H\le2\).

For \(c_K=0\), put \(v_i=c_i+1\) if central pair \(i\) has a double increment **not** forced by \(X\), and \(v_i=c_i\) otherwise. Substitution in the rank-four cubic and Euler formulas gives
\[
Q=\binom{h-1}{2}-\sum_i\binom{v_i}{2},
\qquad
V\le 6\left(h^2-\sum_i v_i^2\right).
\]
The local identities were checked for all 858 choices of \(h,c_i\), matching status, and allowed increment patterns. Thus positive volume requires the **strict** square bound.

Two necessary nefness cuts finished the search: the two largest \(v_i\) sum to at most \(h\), and the five largest sum to at most \(2h\). To see why, take respectively \(2\) or \(5\) edges \(S\), and put \(k=1\) or \(2\). First suppose the central degrees in \(S\) are at most \(k\). Write \(C=\sum_{i\in S}c_i\); of the \(n\) optional doubles in \(S\), let \(l,r\) meet the respective endpoints of \(X\). Empty-flag mass is exactly \(h\) on \(T\) and \(2\) on \(X\), giving \(kh-C\ge2n-2\max(l,r)\). Contracting either endpoint of \(X\) gives a normalized rank-three divisor of top height \(h\). The edges index distinct planes there, so Lemma 3.1 with unit tests gives \(kh-C\ge2\max(l,r)\). Together these imply \(kh\ge C+n=\sum_{i\in S}v_i\). For a higher-degree star at \(p\), put \(t=h-\sum_{i\ni p}c_i\). The nef square on contraction at \(p\) is at most \((t+2)^2-t^2-4(1+n_p)\), where \(n_p\) counts optional doubles at \(p\). Hence the whole star costs at most \(h\); in the five-edge test at most two edges remain, covered by the two-edge cut.

Enumerating all sorted positive multiplicity lists of length at most 15 with \(\sum v_i^2<h^2\) gave:

| \(h\) | Negative-score lists | Excluded by two-edge cut | Then excluded by five-edge cut |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 |
| 4 | 3 | 3 | 0 |
| 5 | 9 | 9 | 0 |
| 6 | 22 | 21 | 1 |
| 7 | 50 | 48 | 2 |
| 8 | 98 | 91 | 7 |

**Sharp boundary certificate.** Take \(I=\{0,\infty\}\) and any of the seven \(X\). On every flat, including \(E\), set
\[
z(F)=(h-1)\mathbf1_{I\subseteq F}+2\mathbf1_{X\subseteq F}+\mathbf1_{T\subseteq F}.
\]
On each strict interval \([P,B]\), assign the weight of each support \(A\subseteq B\) not contained in \(P\) to one point of \(A\setminus P\). These masses certify nefness on all 4,343 intervals. Complete-flag Chow multiplication gave \(V=6(2h-1)>0\); an independent LLPP simplicial-bundle computation gave \(Q=0\) for all 42 choices of \((h,X)\).
