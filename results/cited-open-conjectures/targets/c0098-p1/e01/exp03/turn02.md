REPORT:

**No counterexample.** The exact minima over all punctures and disjoint planes at infinity were **20 directions at \(p=11\)** and **24 at \(p=13\)**. Changing charts sometimes merged directions, but never beat the best original-chart count in either grid.

| \((p,k)\) | \(p\)-point subsets | Planes tested per subset | Disjoint subset–plane pairs | Minimum directions | Pairs attaining minimum |
|---|---:|---:|---:|---:|---:|
| \((11,3)\) | 12 | 1,464 | 6,212 | 20 | 24 |
| \((13,4)\) | 560 | 2,380 | 465,216 | 24 | 120 |

Every subset was nonplanar: a projective plane contained at most 6 and 8 full-grid points, respectively. At \(p=11\), no subset improved on its original chart. At \(p=13\), 152 subsets improved by one direction and 16 by two; the other 392 did not improve.

**Reproducible minimizers.** Start with the specified grid and apply the following maps modulo \(p\). Each map divides by \(h(P)\) and drops the coordinate determined by \(h=1\). Both produced \(p\) distinct affine triples. Independently normalizing each pair difference by its first nonzero coordinate reproduced the projective secant count.

- **\(p=11\):** Omit \((0,0,0)\) and map \((x,y,z)\mapsto(y,z,1)/(x+5)\). An affine frame has determinant \(6\bmod 11\). The pair multiplicities \(1,2,3,4,5,10\) occur for \(6,6,3,2,2,1\) directions, respectively: **55 pairs, 20 directions**.
- **\(p=13\):** Omit \((0,0,0),(0,0,1),(0,1,0)\) and map \((x,y,z)\mapsto(x,z,1)/(y+6)\). An affine frame has determinant \(3\bmod 13\). The multiplicities \(1,2,3,4,5,16\) occur for \(6,6,4,3,4,1\) directions: **78 pairs, 24 directions**, down from 25 in the original chart.

The computation rules out these grids. Separately, the supplied algebraic obstruction rules out a counterexample in general. Translate a nonplanar set to contain \(0\), take its first nonzero moment \(F=M_{A,r}\) from Lemma 7.2, and let \(G\) be the product of \(v\cdot X\) over its \(d\) directions. Wherever \(G(u)\ne0\), projection onto \(u\) is bijective, so \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Thus \(FG\) vanishes everywhere but is a nonzero polynomial. If \(d\le p+1\), (7.17) gives \(FG=\det(X^{[p]},X,U)\) with \(0\le\deg U=r+d-p-1\le r\); negative degree is already impossible. Restricting to each \(v\cdot X=0\) as in (7.20) gives \(v\cdot X\mid v\cdot U\). Lemma 7.3 forces \(U=qX\), making the determinant zero. Hence **\(d\ge p+2\)**, stronger than the conjectured \(p+1\).
