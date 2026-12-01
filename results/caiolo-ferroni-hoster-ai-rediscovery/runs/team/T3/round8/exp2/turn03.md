REPORT:

**No counterexample in H2.** All 69 attainable \((p,q,k,r)\) cases—36 of rank eight and 33 of rank nine—have \(r-1\) **distinct, strictly negative** dual Chow zeros. They give 40 distinct polynomials. Splitting the diagonal dependencies does bring roots closer, but the second endpoint move usually reverses part of the first move’s effect. This rules out the specified parameter grid, not a counterexample elsewhere.

**Exact root certificate.** I enumerated all rational subset ranks by integer elimination, counted flags of flats below each truncation rank, and computed \(G\) by Theorem 4.9. Theorem 4.1 independently gave the coefficients of \(H^*\); in every case they agreed with \((1+x)^{r-1}G(x/(1+x)^2)\). Every \(G\) was square-free. The Sturm variations and rational separators were uniform within each rank:

| Rank | Cases | \(\deg G\) | \(V(-\infty),V(0)\) | Rational endpoints, with one gamma root in each successive interval |
|---|---:|---:|---|---|
| 8 | 36 | 3 | \((3,0)\) | \(-4,-1/2,-1/10,0\), signs \(-,+,-,+\) |
| 9 | 33 | 4 | \((4,0)\) | \(-16,-4,-1/3,-1/17,0\), signs \(+,-,+,-,+\) |

Each negative gamma root lifts to two distinct negative reciprocal Chow roots. Rank eight has one additional simple root at \(-1\); rank nine has none.

**Effect of moving the endpoints.** The diagonal and antidiagonal restrictions both rose from rank five to six after *any* endpoint move, while every row and column restriction was unchanged. At \(k=0\) the union had rank eight exactly when \(p=q\), and rank nine otherwise. Thus the comparison \(33\to44\) below requires no truncation on either side.

At fixed \(k,r\), moving just one endpoint from \(33\) narrowed **every adjacent gamma-root gap in all 28 comparisons**. Moving the other endpoint to restore symmetry then widened every gap in 16/16 rank-eight and 11/12 rank-nine comparisons. For example, at \(k=0,r=8\), the gap between the two gamma roots nearest zero lies in these disjoint rational intervals:

| \((p,q)\) | Gap enclosure, in units of \(10^{-8}\) |
|---|---|
| \((3,3)\), baseline | \([10445839,10445841]\) |
| \((4,3)\), one endpoint moved | \([10027889,10027891]\) |
| \((4,4)\), symmetry restored | \([10185465,10185467]\) |

The smallest adjacent gamma gap in the entire search occurred at \(k=0,r=9\) for every \(p\ne q\), between the two roots nearest zero. It lies in \([574850442,574850443]/10^{10}\).

**Exact \(H^*\) catalogue.** Each entry lists the coefficients from the constant term through degree \(\lfloor(r-1)/2\rfloor\); reflection about degree \((r-1)/2\) gives the full polynomial. Here \(43\) denotes \((p,q)=(4,3)\), `=43` means the same vector as \(43\) at that \(k,r\), and a dash means the rank is unattainable.

| \(k\) | \(pq\) | \(H^*\), rank 8 | \(H^*\), rank 9 |
|---:|---|---|---|
| 0 | 33 | 273, 46672, 658965, 2179870 | — |
| 0 | all \(p\ne q\) | 315, 56686, 824087, 2764272 | 111, 40835, 980218, 5342103, 9154488 |
| 0 | 44 | 303, 53722, 772571, 2576844 | — |
| 0 | 77 | 299, 52734, 755399, 2514368 | — |
| 1 | 33 | 723, 123340, 1749444, 5806401 | 273, 94067, 2186490, 11716361, 19969701 |
| 1 | 43, 34 | 777, 136148, 1958976, 6544837 | 416, 149964, 3557240, 19244638, 32895233 |
| 1 | 73 | =43 | 414, 148960, 3528024, 19068170, 32582853 |
| 1 | 37 | =43 | 415, 149462, 3542632, 19156404, 32739043 |
| 1 | 44 | 765, 133184, 1907460, 6357409 | 303, 108209, 2556698, 13808711, 23592657 |
| 1 | 77 | 761, 132196, 1890288, 6294933 | 299, 106229, 2501230, 13483323, 23022661 |
| 1 | 47, 74 | =43 | 418, 150968, 3586456, 19421106, 33207613 |
| 2 | 33 | 1413, 229078, 3191755, 10518410 | 697, 220165, 4943244, 26046199, 44165174 |
| 2 | 43, 34 | 1486, 246169, 3470384, 11499197 | 894, 298286, 6871060, 36655422, 62388372 |
| 2 | 73, 37 | =43 | 890, 296531, 6822576, 36369617, 61886148 |
| 2 | 44 | 1469, 241970, 3397403, 11233674 | 767, 250997, 5735824, 30491903, 51846070 |
| 2 | 77 | 1465, 240982, 3380231, 11171198 | 757, 246525, 5614086, 29785147, 50611388 |
| 2 | 47, 74 | =43 | 899, 300543, 6934152, 37029461, 63046786 |
| 4 | 33 | 5288, 820225, 11239385, 36793863 | 3955, 1197645, 26353565, 137352629, 232080328 |
| 4 | 43 | 5396, 845253, 11643397, 38208719 | 4356, 1361187, 30457571, 160137496, 271326194 |
| 4 | 34 | 5395, 845006, 11639104, 38193100 | 4347, 1356704, 30329804, 159377825, 269988939 |
| 4 | 73 | =43 | 4340, 1353914, 30253687, 158927145, 269194762 |
| 4 | 37 | =43 | 4331, 1350658, 30171196, 158461127, 268386494 |
| 4 | 44 | 5379, 841054, 11570416, 37943196 | 4229, 1312326, 29274206, 153704463, 260324726 |
| 4 | 77 | 5375, 840066, 11553244, 37880720 | 4201, 1300628, 28962847, 151913167, 257203284 |
| 4 | 47 | =43 | 4371, 1368464, 30666743, 161393875, 273546508 |
| 4 | 74 | =34 | 4372, 1367493, 30626868, 161128212, 273064866 |
