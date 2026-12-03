REPORT:

**The five-copy join is a counterexample to Stapledon’s Conjecture 12.2.** It is a 24-dimensional lattice polytope with \(G=S_3\times C_5\). Every coefficient of \(\varphi[t]\) is effective, but a permutation realization of \(\varphi[1]\) would force an \(S_3\)-set whose permutation character contains the sign character with multiplicity \(-1\).

**Explicit polytope.** Let \(e_1,e_2,e_3\) be the standard basis of \(\mathbb Z^3\), and put \(u=(1,1,1)\). In coordinates \((x,w,h)\) on \(\mathbb Z^5\), take the seven seed vertices
\[
V=\{(0,1,1)\}\ \cup\
  \{(-e_i,-1,1),(u-e_i,-1,1):1\le i\le3\},
\]
where the first \(0\) is the zero vector in \(\mathbb Z^3\). In \(M'=(\mathbb Z^5)^5\), let \(P\) be the convex hull of the 35 vectors obtained by placing one member of \(V\) in one block and zeros in all other blocks. Height is the sum of the five \(h\)-coordinates. The seed spans its block linearly, so \(P\) has dimension 24 at height one. Let \(S_3\) permute the three \(x\)-coordinates simultaneously in every block, and let \(z\) generate \(C_5\) by rotating the blocks.

**Exact seed computation.** Write \(F_s(t)\) for the seed numerator evaluated at \(s\in S_3\). To count fixed lattice points at height \(k\), enumerate \(w,x_i\in[-k,k]\cap\mathbb Z\), with the \(x_i\) constant on cycles of \(s\). Set \(q=k-w\) and \(B=2\sum_i x_i+q\). The exact membership test is
\[
0\le B\le 3q,\qquad 6\max_i x_i\le B.
\]
Indeed, the section at \(w\) consists of \(x=bu-c\) with \(0\le b\le q/2\), \(c_i\ge0\), and \(\sum_i c_i=q/2\), so \(6b=B\). The enumeration gives:

| \(s\) | Fixed counts, starting at \(k=0\) | Coefficients of \(F_s(t)\), low degree first |
|---|---|---|
| \(e\) | 1, 9, 43, 139, 351 | 1, 4, 8, 4, 1 |
| \((12)\) | 1, 5, 19, 47, 97, 173, 283, 431 | 1, 2, 6, 2, 1 |
| \((123)\) | 1, 3, 7, 13, 21, 31, 43, 57, 73 | 1, 1, 2, 1, 1 |

These finite lists determine the series exactly: for \(r=\operatorname{ord}(s)\) and \(p=2+\#\mathrm{cycles}(s)\), the fixed count is a quasi-polynomial of period dividing \(r\) and degree at most \(p-1\). The table gives \(p\) counts per residue class. Multiplying the resulting series by the seed determinant \((1-t)^2\prod_{c}(1-t^{|c|})\), over cycles on the three coordinates, gives the displayed \(F_s\).

**Effectiveness certificate.** The cone of \(P\) is the product of the five seed cones. At \((s,1)\) the five fixed cone points are independent. At \((s,z^j)\) for \(j\ne0\bmod 5\), one \(s^5\)-fixed seed point determines the tuple, at five times its height. The block determinant is then \(\det(I-t^5s^5)\) on one seed block. Since \(s^5\) is conjugate to \(s\),
\[
\varphi[t](s,1)=F_s(t)^5,\qquad
\varphi[t](s,z^j)=F_s(t^5)\quad(j\ne0\bmod5).
\]

In the class order of the table, put
\[
D(x,y,w)=\left(\frac{x+3y+2w}{6},\frac{x-3y+2w}{6},\frac{x-w}{3}\right).
\]
This gives multiplicities in trivial, sign, standard order. Apply \(D\) to the three \(F_s(t)^5\) to get \(U\), and to the three \(F_s(t^5)\) to get \(T\). By character orthogonality the multiplicity triples are \((U+4T)/5\) for the trivial \(C_5\)-character and \((U-T)/5\) for each nontrivial one. Exact coefficient expansion gives integers throughout:

| \(C_5\)-character | Degrees 0 and 20 | Degrees 1 and 19 | Componentwise minima over degrees 2–18 |
|---|---:|---:|---:|
| Trivial | \((1,0,0)\) | \((2,0,1)\) | \((15,1,12)\) |
| Each nontrivial | \((0,0,0)\) | \((2,0,1)\) | \((15,1,12)\) |

There are no higher coefficients. Thus \(\varphi[t]\) is effective.

**Permutation obstruction.** Suppose \(\varphi[1]=\mathbb C[X]\) for a finite \(G\)-set \(X\). Since \((s,z)^6=(1,z)\) for every \(s\in S_3\), a point fixed by \((s,z)\) is fixed separately by \(z\) and \(s\). Hence \(s\mapsto\varphi[1](s,z)\) must be the permutation character of the \(S_3\)-set \(X^{C_5}\). But its class values are the three seed sums \((18,12,6)\), whose sign multiplicity is
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
This rules out every permutation realization of the equivariant volume.
