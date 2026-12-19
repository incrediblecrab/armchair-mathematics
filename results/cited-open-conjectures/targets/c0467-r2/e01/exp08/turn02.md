REPORT:

**The proposed 19-dimensional join is a counterexample to Stapledon’s Conjecture 12.2.** Its equivariant \(H^*\)-polynomial is effective in every degree, but a permutation realization of \(\varphi[1]\) would force an \(S_3\)-set whose permutation character contains the sign representation with multiplicity \(-2\).

**Construction.** Let \(u=(1,1,1)\), let \(e_i\) be the standard basis vectors of \(\mathbb Z^3\), and set
\[
Q=\operatorname{conv}\bigl(\{(0,0,0,1)\}\cup
 \{(-e_i,-1),(u-e_i,-1):1\le i\le3\}\bigr),\qquad
R=\operatorname{conv}\{(0,0),(5,-1),(6,-1),(6,1),(5,1)\}.
\]
In \(\mathbb Z^5\oplus(\mathbb Z^3)^5\), embed \(Q\) and five copies of \(R\) in separate summands, each with a final coordinate \(1\) and zeros in all other summands. Let \(P\) be their convex hull. The height is the sum of those six final coordinates; there is no sublattice restriction. Let \(G=S_3\times C_5\). The \(S_3\) factor permutes the first three coordinates of \(Q\) and sends \((x,y)\mapsto(x,\operatorname{sgn}(s)y)\) in every polygon. A generator \(c\) of \(C_5\) cycles the five polygons and fixes \(Q\) pointwise.

**Exact numerator computation.** Multiplying the fixed-lattice-point series by the corresponding determinants gives these class numerators:
 
| \(s\in S_3\) | \(q_s(t)=\varphi_Q[t](s)\) | \(r_s(t)=\varphi_R[t](s)\) |
|---|---|---|
| \(e\) | \(1+4t+8t^2+4t^3+t^4\) | \(1+8t+5t^2\) |
| \((12)\) | \(1+2t+6t^2+2t^3+t^4\) | \(1+6t+5t^2\) |
| \((123)\) | \(1+t+2t^2+t^3+t^4\) | \(1+8t+5t^2\) |

To reproduce the \(Q\) counts, for each integer \(-k\le w\le k\) put \(\lambda=(k-w)/2\). Count integer triples \(x\) constant on the cycles of \(s\) satisfying
\[
0\le v=(\lambda+\textstyle\sum_i x_i)/3\le\lambda,\qquad \max_i x_i\le v.
\]
These are exactly the points in the slice: \(x=vu-a\) with \(a_i\ge0\) and \(\sum_i a_i=\lambda\). Counts through \(k=4,7,8\), respectively, suffice exactly: for \(m=\operatorname{ord}(s)\) and \(p=2+\#\mathrm{cycles}(s)\), the fixed polytope has denominator dividing \(m\) by vertex averaging, so its Ehrhart numerator over \((1-t^m)^p\) has degree \(<mp\). For \(R\), the count uses \(5|y|\le x\le6k,\ |y|\le k\), with \(y=0\) for odd \(s\).

**Effectiveness certificate.** At \((s,1)\) the join numerator is \(q_s(t)r_s(t)^5\). At \((s,c^j)\), \(j\ne0\bmod 5\), it is \(q_s(t)r_s(t^5)\): a fixed polygon tuple is determined by one block fixed by the fifth power of the polygon action, with five times its height. The cyclic-block determinant likewise reduces to the one-block determinant at \(t^5\).

Thus for an \(S_3\)-irreducible \(\chi\), the multiplicity polynomial after tensoring \(\chi\) with a \(C_5\)-character is
\[
M_{\chi,d}(t)=\frac1{30}\sum_{s\in S_3}\chi(s)q_s(t)
       \bigl(r_s(t)^5+d\,r_s(t^5)\bigr),
\]
where \(d=4\) for the trivial \(C_5\)-character and \(d=-1\) for each nontrivial one. Exact expansion gave the following values. **Every entry equals both** \(M_{\chi,d}(1)\) **and** \(\sum_i|[t^i]M_{\chi,d}|\).

| \(d\) | trivial | sign | standard |
|---|---:|---:|---:|
| \(4\) | 836536 | 239224 | 430304 |
| \(-1\) | 836394 | 239226 | 430248 |

These are integer polynomials of degree at most 14. Equality of the two sums certifies that none of their coefficients is negative, covering all 15 irreducibles of \(G\).

**Non-permutation certificate.** If \(\varphi[1]=\mathbb C[X]\) for a finite \(G\)-set \(X\), then \(\varphi[1](s,c)\) counts the points of \(X^{C_5}\) fixed by \(s\): the orders of \(s\) and \(c\) are coprime, so fixing \((s,c)\) is equivalent to fixing both separately. The three class values \(q_s(1)r_s(1)\) are \(252,144,84\). Hence the sign multiplicity on \(\mathbb C[X^{C_5}]\) would be
\[
\frac{252-3\cdot144+2\cdot84}{6}=-2.
\]
No such \(X\) exists.
