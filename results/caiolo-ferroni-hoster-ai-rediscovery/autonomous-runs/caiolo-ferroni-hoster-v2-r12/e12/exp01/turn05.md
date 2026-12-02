REPORT:

**No counterexample in the specified range.** All six ordered pairs \(p,s\ge2\) with \(p+s\le6\) were tested at every rank from 7 to full rank \(p+s+3\). All 14 dual Chow polynomials have \(r-1\) **distinct, strictly negative** zeros.

Let \(d=\lfloor(r-1)/2\rfloor\) and write
\[
H^*(x)=(1+x)^{r-1-2d}x^dQ\!\left((1+x)^2/x\right).
\]
Every computed \(Q\) was square-free. The table gives exact Sturm variations at \((-\infty,0,+\infty)\). The cuts provide a second certificate: together with \(-\infty\) and \(0\), they give alternating signs for every \(Q\) at that rank.

| Rank | Cases | Sturm variations | Internal cuts | Signs |
|---:|---:|---|---|---|
| 7 | 6 | \((3,0,0)\) | \(-5,-1\) | \(-,+,-,+\) |
| 8 | 5 | \((3,0,0)\) | \(-9,-2\) | \(-,+,-,+\) |
| 9 | 3 | \((4,0,0)\) | \(-20,-3,-1/2\) | \(+,-,+,-,+\) |

Each negative \(Q\)-root lifts to two distinct negative reciprocal \(H^*\)-roots, one on either side of \(-1\). Rank 8 has the additional simple root \(-1\).

**Exact computation.** With \(c=1\), the columns were \((1,u_1,\ldots,u_p,b,a,v_1,\ldots,v_s)\), where \(u_i,a\in\mathbb F_4^\times\setminus\{1\}\), \(b\in\mathbb F_4^\times\setminus\{u_1,\ldots,u_p\}\), and \(v_j\in\mathbb F_4^\times\setminus\{a\}\). I counted flags using actual hyperplane traces of these columns, not a direct sum of the arms. In a rank-\(k\) span, a flag ending at rank \(j<k\) is counted in exactly \((4^{k-j}-1)/3\) ambient hyperplanes. I evaluated the incidence inverse \(H^*=C^{-1}Z(-x)\), where for rank gap \(j\), \(C_{FG}=(-1)^j(1+x+\cdots+x^j)\) and \(Z(-x)_{FG}=(-x)^j\). The flag-\(h\) formula of Theorem 4.9 gave the same coefficients in every case.

For the initial 48-column case \((2,2,7)\),
\[
Q(y)=1109052y^3+28496355y^2+61707643y+8971895.
\]
For the 144-column full-rank case \((4,2,9)\),
\[
Q(y)=29779802766y^4+1817248251029y^3+11026108012069y^2
     +10436648600826y+879266006221.
\]

**Trend.** At rank 9, all four ordered \(Q\)-roots moved strictly left from \((2,4)\) to \((3,3)\) to \((4,2)\), as certified by disjoint rational isolating intervals. At rank 7, all three moved left on the first step and **right** on the second. Thus monotone root motion fails across these truncations, but real-rootedness does not. This family is ruled out as a source of counterexamples in the tested range; it does not settle Conjecture 7.3 in general.
