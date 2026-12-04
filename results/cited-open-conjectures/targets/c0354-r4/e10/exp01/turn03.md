REPORT:

**No counterexample exists at slack seven.** For every \(p\ge q\ge1\) and \(n=p+q+7\), the maximum cardinality is
\[
2^n w(n,p,q)=2\max\{E,G(q+3)\},\qquad
E=L(p+6,3),\quad G=L(p+4,2),
\]
where \(L(d,h)=\sum_{i=0}^h\binom di\). Both terms are attained: use one free coordinate, allow at most \(h\) holes on a block of size \(p+2h\), and at most \(3-h\) ones on the remaining block of size \(q+2(3-h)\). Taking \(h=3\) gives \(2E\); taking \(h=2\) gives \(2G(q+3)\). This confirms the tested hypothesis, not the conjecture at arbitrary slack.

**Saturated rows.** The self-pair tests leave exactly eight saturated traces: for each \(a=0,1,2,3\), an initial run of either \(2a\) or \(2a+1\) ones followed by zeros. Reverse-complementing the latter gives the even-run case with the parameters exchanged. For \(\delta>0\), put \(x=p-1\) and \(y=a(q-1)-kp>0\), using \(p,q\) in the chosen orientation. Exact expansion gives:

| \((a,k)\) | \(2[pfv-(p-1)gu]\) |
|---|---|
| \((1,3)\) | \(3x^2+4xy+y^2+27x+15y+56\) |
| \((2,2)\) | \(2x^2+2xy+18x+4y+32\) |
| \((3,1)\) | \(3x^2+23x+32\) |

All three are strictly positive **without assuming \(p\ge q\)**. Thus the neighboring product covers the boundary-layer excess in either orientation; when \(a=0\) or \(\delta\le0\), the original product already bounds the layer sum.

**Unsaturated rows.** The seven-bit prefix-cap graph had 202 vertices, 18,373 edges and 2,470 maximal cliques. I paired every clique with every reverse-complement suffix clique: **6,100,900 ordered pairs**. For each common trace I maximized \(L(p,a)L(q,b)\) under both caps and \(a+b\le2\). This exhausts the tables because each feasible table projects into a maximal clique on each side, and lowering caps preserves compatibility. Each maximizing witness was checked against both pair inequalities, including self-pairs.

Across the 73 prescribed endpoints for \(p\le20\), the exact unsaturated maximum was \(12p^2+50p+66\) on \(q=p\), was \(272\) at \((3,2)\) and \(472\) at \((5,3)\), and was \(2[E-\binom p3]\) elsewhere. All eight product splits were compared at each endpoint. The only ties were **128 at \((1,1)\)** and **186 at \((2,1)\)**. The closest strict result was **258 versus 260 at \((3,1)\)**.

**Why the finite search suffices.** Each fixed unsaturated table’s score is convex in \(q\), while the benchmark is affine on either side of \(E/G-3\); hence the clipped floor, ceiling and outer endpoints suffice. For \(p=3t+r\), \(r\in\{0,1,2\}\), exact expansion places the crossing strictly between \(t\) and \(t+1\) for \(t\ge6\). On the four rays \(q=1,t,t+1,p\), each table score divided by \(t^2\) is nonincreasing. For the winning undoubled product \(T\), every polynomial \(6(tT'-2T)\) has nonnegative coefficients in \(t-6\), with constant term at least \(1170\). Thus \(T/t^2\) strictly increases, and the strict margins computed at \(p=18,19,20\) cover the entire tail.
