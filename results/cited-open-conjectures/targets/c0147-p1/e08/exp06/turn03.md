REPORT:

No counterexample. Exact division by every proposed repeated-root factor succeeded. For all six source–target pairs, the entire quadratic band is nonnegative for **every** \(k\) beyond the last stripped root. For \((12,11,9)\to(4^8)\), the stronger direct test found no negative coefficient in **any degree** at \(k=4,5,6\).

Write \(F=[s_\lambda]J_\mu(q,t)\), \(N_k=F(q,q^k)/(1-q)^{|\mu|}\), and \(S=\sum_j j b_j\). The tested degrees were \(d=S+2k+h\), \(0\le h<k\). The sign counts below are exact counts for the finite scans; the last column gives the cutoff used to certify all larger \(k\).

| \(\mu\) | \(\lambda\) | Multiplicities stripped | \(S\) | Finite \(k\) scan | Positive / zero | Cutoff \(H\) |
|---|---|---|---:|---|---:|---:|
| \((10,8,6)\) | \((3^8)\) | \((3,2,1)\) | 10 | 4–199 | 19,888 / 6 | 100 |
| \((11,8,5)\) | \((3^8)\) | \((3,2,1)\) | 10 | 4–209 | 21,929 / 10 | 105 |
| \((13,3,2)\) | \((3^6)\) | \((2,2,1,1)\) | 13 | 5–193 | 18,711 / 0 | 97 |
| \((12,11,9)\) | \((4^8)\) | \((4,2,1)\) | 11 | 4–339 | 57,603 / 21 | 170 |
| \((11,9,4)\) | \((3^8)\) | \((1,1,1)\) | 6 | 4–209 | 21,915 / 24 | 105 |
| \((14,11,5)\) | \((3^{10})\) | \((1,1,1,1)\) | 10 | 5–335 | 56,189 / 81 | 168 |

**Exact certificate.** I recovered \(F\) by three-variable Cauchy projection, sharing the target expansion for the first two sources, and divided in \(\mathbb Z[q,t]\) by \(\prod_j(q^j-t)^{b_j}\) with zero remainder. At every finite-scan position, the stripped quadratic expression agreed with extraction from the unstripped \(F\). The last two rows retain the simple-root shift to start exactly where the previously certified linear band ends; their actual root orders were \((3,2,1)\) and \((3,3,2,1)\), respectively.

For the infinite range, put \(u=k-1-h\) and \(n=|\mu|\). Each term \(f_{a,i}q^at^i\) of \(F\) contributes \(f_{a,i}\binom{d-a-ki+n-1}{n-1}\), taken as zero when \(d<a+ki\). Outside \(h,u<H\), only \(i\le3\) can contribute. On each strip with one coordinate fixed below \(H\), and on the quadrant \(h,u\ge H\), the contributing branches give a polynomial of degree at most \(n-1\). **All 43,308 Newton forward-difference coefficients were nonnegative**, certifying the unbounded ranges.

For the direct check on \((12,11,9)\to(4^8)\), \(N_3=0\) despite the width test allowing it. At \(k=4,5,6\), the exact supports were respectively \([29,340]\), \([29,401]\), and \([29,462]\). Each polynomial was reciprocal, began with coefficient \(1\), and was weakly increasing through its midpoint.

The repeated-root computation worked, but these quadratic bands are **ruled out as a source of counterexamples**. In particular, the stripped quadratic layer for \((12,11,9)\) contains a coefficient of \(-586{,}936\); it does not yield a negative normalized Schur coefficient. The evidence favors the conjecture without settling it generally.
