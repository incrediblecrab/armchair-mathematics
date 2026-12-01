REPORT:

**No counterexample.** All four rank-five matroids have dual Chow polynomials with four distinct negative zeros. None loses even the stronger margin \(B^2>8AC\); nonreal zeros would require \(B^2<4AC\).

Write \(H^*(x)=A(1+x)^4+Bx(1+x)^2+Cx^2\). The exact certificates are:

| Field and layer rule | Points | \(A\) | \(B\) | \(C\) | \(B^2-4AC\) | \(B^2-8AC\) |
|---|---:|---:|---:|---:|---:|---:|
| \(\mathbb F_5\), aligned | 250 | 1,857,024 | 3,537,103 | 514,474 | 8,689,535,371,105 | 4,867,973,109,601 |
| \(\mathbb F_5\), switch \((2,3)\) | 250 | 1,765,296 | 3,075,952 | 410,971 | 6,559,538,856,640 | 3,657,597,006,976 |
| \(\mathbb F_7\), switch \((5,1,1)\) | 1,029 | 76,589,248 | 75,606,969 | 6,890,129 | 3,605,574,566,434,993 | 1,494,735,371,503,025 |
| \(\mathbb F_7\), switch \((3,2,2)\) | 1,029 | 76,216,064 | 74,934,521 | 6,789,777 | 3,545,222,123,988,529 | 1,475,261,810,477,617 |

The columns are \((1,a,b,c,d)^\mathsf T\). In order \(a=0,\ldots,q-1\), the indicated blocks constrain \(b\), then \(c\), then \(d\) as needed; the aligned control always constrains \(b\). The constrained coordinate lies in \(\{0,1\}\) for \(q=5\) or \(\{0,1,2\}\) for \(q=7\); the others are free.

I counted flags of spanned affine subspaces and applied Theorem 4.9: \(A=\beta_{1234}\), \(B=\beta_{234}+\beta_{134}+\beta_{124}\), and \(C=\beta_{24}\). The graph-and-cylinder convolution independently gave the same triples for \(q=5\). In every row, positivity of \(A,B,C\) and the displayed discriminant give two distinct negative roots of \(A+Bz+Cz^2\). Each lifts under \(z=x/(1+x)^2\) to a negative reciprocal pair.

At fixed point count, the two-way switch raises \(4AC/B^2\) only from \(0.305454\) to \(0.306711\); balancing the three-way switch lowers it from \(0.369259\) to \(0.368636\). These switches are not promising as counterexamples: neither comparison approaches the stronger threshold \(1/2\), let alone the failure threshold \(1\).
