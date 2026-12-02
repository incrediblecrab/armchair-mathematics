REPORT:

**No counterexample.** The complete tree \(C\) was the unique minimizer among all unlabeled trees of maximum degree exactly three at \(n=19,21,23\): respectively 23,845, 114,795, and 565,733 trees, with no diameter restriction. At each order, the closest rival also had just one degree-two vertex. The minimum radius increased strictly with each additional pair of degree-two vertices. This rules out the subdivision hypothesis at these three orders, not in general.

**Exact certificate.** Of the 704,370 nonisomorphic rivals, 704,206 satisfied \(2W(T)/n>U(C)\). For the remaining 164, integer cross-multiplication gave \(L(T,D_T^r\mathbf1)>U(C,D_C^{96}\mathbf1)\): 132 separated at \(r=1\), and the other 32 at \(r=3\). No root isolation was needed to establish strict minimality. Enumeration used the unique centroid at odd order and unordered rooted branches of size at most \(\lfloor n/2\rfloor\); automorphism-weighted counts matched the labeled Prüfer count in every bucket.

**Closest rival in each bucket.** Each entry is `tree count / g`, where the minimum rival gap \(\rho(T)-\rho(C)\) lies in the exact rational interval \([g,g+10^{-8}]\). Counts include \(C\); rival minima exclude it. These minima were certified by comparing against a separate incumbent in each bucket, including trees already eliminated against \(C\).

| Degree-two vertices | \(n=19\) | \(n=21\) | \(n=23\) |
|---:|---:|---:|---:|
| 1 | 98 / 0.43912971 | 207 / 1.08160079 | 451 / 0.90689387 |
| 3 | 1,299 / 0.74349868 | 3,428 / 1.33986850 | 8,958 / 1.15764948 |
| 5 | 5,139 / 1.98863830 | 16,853 / 2.40358714 | 53,832 / 2.17858688 |
| 7 | 8,334 / 3.35585533 | 35,204 / 3.32559517 | 139,811 / 2.96935265 |
| 9 | 6,298 / 6.53852879 | 35,480 / 6.31723981 | 181,337 / 5.00379499 |
| 11 | 2,264 / 11.15760663 | 18,230 / 9.80213992 | 124,746 / 9.08839604 |
| 13 | 386 / 19.41732468 | 4,750 / 16.67469059 | 46,462 / 13.61302502 |
| 15 | 27 / 33.20927194 | 610 / 27.02211503 | 9,176 / 21.94936253 |
| 17 | — | 33 / 44.66172539 | 920 / 35.32609745 |
| 19 | — | — | 40 / 57.06885085 |

For every \(k\ge3\) in the table, the closest rival has the same construction: put \(b=(n-k-2)/2\) and assign degrees in breadth-first order as \(b\) threes, \(k\) twos, then \(b+2\) ones, filling each parent's child slots before moving to the next parent. At \(k=1\) that construction gives \(C\) itself. The closest **noncomplete** trees for \(k=1\) have the following parent lists; entries give the parents of vertices \(1,\ldots,n-1\), with root \(0\).

| \(n\) | Parent list |
|---:|---|
| 19 | `0,1,1,0,4,5,5,4,8,8,0,11,12,12,11,15,15,17` |
| 21 | `0,1,1,3,3,0,6,7,7,6,10,10,0,13,14,14,13,17,17,19` |
| 23 | `0,1,2,1,4,4,0,7,8,8,7,11,11,0,14,15,15,14,18,18,20,20` |
