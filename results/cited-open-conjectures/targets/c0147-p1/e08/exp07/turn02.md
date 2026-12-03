REPORT:
All **42 normalized Schur coefficients were strictly positive**. The smallest was \(1\), at \(\mu=(20,16)\), \(\lambda=(12,12,12)\), \(k=3\), \(d=16\). This rules out a counterexample in the proposed quadratic window, but not elsewhere in these polynomials or in Haglund’s conjecture generally.

Each entry lists consecutive coefficients starting at \(d=3r+2(k-1)\) and ending at \(d=3r+3(k-1)-1\).

| \(k\) | \(r=2\) | \(r=3\) | \(r=4\) |
|---|---|---|---|
| 3 | 171, 1136 | 27, 378 | 1, 36 |
| 4 | 7446, 34367, 137463 | 4089, 31894, 205698 | 704, 9177, 92130 |
| 5 | 146675, 533836, 1765078, 5375382 | 210279, 1178181, 5840738, 26116673 | 92874, 769227, 5449547, 33940202 |
| 6 | 1810391, 5567997, 15968769, 43067279, 109971873 | 5878033, 26367955, 108325845, 412187485, 1465774635 | 5459543, 34043775, 190444143, 970260905, 4555206181 |

For the exact computation, I summed horizontal-strip tableau weights using Bhattacharya’s (22)–(24), multiplied by the cell product (1.1), and extracted \(F=[s_{(3r,3r,3r)}]J_{(5r,4r)}\) by the three-variable Schur alternant. For each tested \(r\), every \([q^at^i]F\) with \(a+i<3r\) vanished. Thus a term with \(i\ge3\) specializes to degree \(a+ki\ge3r+3(k-1)\), beyond the window. All 42 binomial sums from the first three layers also matched direct specialization of the untruncated strip products followed by division by \((1-q)^{9r}\).

The \(t^0,t^1,t^2\) layers began with \(q^{4r},-q^{4r-2},2q^{4r-3}\), respectively, for all three shapes. The negative linear term did not produce a negative normalized coefficient; the quadratic layer contributed positively in 19 entries and zero in the other 23.
