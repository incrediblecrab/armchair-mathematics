REPORT:
No counterexample. For every outer partition \(\nu\) with exactly five or six parts and \(|\nu|\le 26\), the exact search found **1,448,702** ordered triples with three noncollinear LR tableaux. In every case, the rational row-count polytope was exactly their triangle.

| Parts of \(\nu\) | Positive LR coefficients | Coefficient \(3\) | Noncollinear triples | Strictly larger polytopes |
|---:|---:|---:|---:|---:|
| 5 | 5,623,978 | 543,603 | 523,069 | 0 |
| 6 | 9,064,106 | 938,261 | 925,633 | 0 |

An independent Pieri computation reproduced the base counts at every outer size. For each noncollinear triple, an exact rational tangent-cone calculation at the centroid ruled out feasible directions outside the three tableaux’s affine plane. Within that plane, each triangle edge had an LR inequality with zero slack at its two endpoints and positive slack at the opposite vertex. These three inequalities force all barycentric coordinates to be nonnegative. Since the triangle contains no lattice points other than its vertices, it is unimodular in its plane lattice. Thus every retained triple gives \(\binom{M+2}{2}\) **for all stretches**, not just for small \(M\).

For an explicit example, take \((\lambda,\mu,\nu)=((2,1,1),(3,2,1,1),(4,3,2,1,1))\). At stretch \(M\), let \(x\) count ones in row 2 and \(y\) count twos in row 3. Row 1 is all ones; row 3 has no ones because every cell has a cell above it. All \(M\) fours must be in row 5: the lattice word excludes them from rows 1–3, and every row-4 cell has a cell below it. Content therefore forces the five row-count vectors, in increasing letter order, to be
\[
(2M),\quad (x,2M-x),\quad (0,y,M-y),\quad (M-x,x-y,y),\quad (0,0,0,M).
\]
The LR inequalities reduce exactly to \(0\le y\le x\le M\). The three base tableaux are \((x,y)=(0,0),(1,0),(1,1)\); no rational point lies outside their triangle.

The strict-containment hypothesis is ruled out in the searched range. The evidence supports the quadratic branch there; it does not settle the general conjecture or the collinear cases.
