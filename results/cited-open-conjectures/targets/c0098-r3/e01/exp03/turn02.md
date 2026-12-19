REPORT:

**No counterexample exists in either chart search.** The exact minima are **22 directions at \(p=11\)** and **89 at \(p=23\)**. Moreover, the supplied Lemma 7.3 includes the equality case \(e=r\), so the proposed general argument proves the stronger bound \(\lvert D\rvert\ge p+2\).

| Configuration | Deletions | Valid charts per deletion | Deletion–chart pairs | Min–max directions | Pairs attaining minimum |
|---|---:|---:|---:|---:|---:|
| \(D_4,\ p=11\) | 12 | 448 | 5,376 | 22–30 | 48 |
| \(F_4,\ p=23\) | 24 | 3,744 | 89,856 | 89–106 | 576 |

Every deletion retained four linearly independent homogeneous representatives, certifying nonplanarity in every valid chart. Both minima are attained by deleting \([1:1:0:0]\) and taking the affine points \(v/\lambda(v)\). At \(p=11\), use \(\lambda=(1,-1,0,2)\): counting normalized affine differences gives **6 directions containing 1 pair each, 15 containing 3, and 1 containing 4**. At \(p=23\), use \(\lambda=(1,-1,2,3)\): the corresponding counts are **45 containing 1, 21 containing 3, 22 containing 6, and 1 containing 13**. These account for all 55 and 253 unordered pairs, respectively.

**Why the general bound follows.** Translate a nonplanar \(A\) to contain zero, so it spans \(\mathbb F_p^3\). Let \(F=M_{A,r}\) be its first nonzero moment; Lemma 7.2 gives \(1\le r\le p-2\). Put \(G=\prod_{[v]\in D}(v\cdot X)\), choosing one representative per direction. Wherever \(G(u)\ne0\), the \(p\) projections \(a\cdot u\) are distinct, so \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Thus \(FG\) is a nonzero polynomial vanishing on \(\mathrm{PG}(2,p)\).

By (7.17), \(FG=\det(X^{[p]},X,U)\) with \(U\) homogeneous of degree \(e=r+|D|-p-1\); a negative \(e\) is already impossible. For each \([v]\in D\), substitute \(X=Ys+Zt\) for an \(\mathbb F_p\)-basis \(s,t\) of \(\ker(v\cdot X)\). The determinant becomes the polynomial identity
\[
0=(Y^pZ-Z^pY)\det(s,t,U(Ys+Zt)).
\]
The first factor is not the zero polynomial, so \(v\cdot U\) vanishes identically on that plane. Hence \(v\cdot X\mid v\cdot U\) for every determined direction, exactly the divisibility Lemma 7.3 requires for all pair differences. If \(|D|\le p+1\), then \(0\le e\le r\), and the lemma forces \(U=qX\). That makes the determinant zero, contradicting \(FG\ne0\). Thus the chart hypothesis is ruled out, and the conjectured \(p+1\) bound holds with one direction to spare.
