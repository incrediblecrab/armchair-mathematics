REPORT:

**The 19-dimensional join is a counterexample to Stapledon’s Conjecture 12.2.** Its equivariant \(H^*\)-polynomial is effective in every degree. If its volume were the character of a permutation action on a finite set \(X\), the \(S_3\)-action on \(X^{C_5}\) would have sign multiplicity \(-1\).

**Explicit polytope.** Let \(u=(1,1,1)\), and let \(Q\subset\mathbb R^5\), in coordinates \((x,w,h)\), be the convex hull of
\[
(0,1,1),\qquad (-e_i,-1,1),\qquad (u-e_i,-1,1)\quad(1\le i\le3),
\]
where the first \(0\) is the zero vector in \(\mathbb R^3\). Take the rank-20 lattice
\[
L=\mathbb Z^5\oplus
\left\{y\in(\tfrac12\mathbb Z)^{3\times5}:
                  \sum_j y_{ij}\in\mathbb Z\text{ for each }i\right\},
\qquad \operatorname{ht}(x,w,h,y)=h+\sum_{i,j}y_{ij}.
\]
With \(E_{ij}\) the matrix units, set
\[
P=\operatorname{conv}\big((Q,0)\ \cup\ \{(0,E_{ij}):1\le i\le3,\ 1\le j\le5\}\big).
\]
Its vertices have height one and span the ambient vector space, so \(\dim P=19\). Let \(G=S_3\times C_5\): \(S_3\) simultaneously permutes the \(x_i\) and the rows of \(y\), while a generator \(z\) of \(C_5\) cyclically rotates the columns. Both actions preserve \(L,P\), and height.

**Exact numerator computation.** Write \(F_s=\varphi_Q[t](s)\). At dilation \(k\) and coordinate \(w\), put \(m=k-w\). The section of \(kQ\) consists of \(x=ru-a\) with \(a_i\ge0\), \(\sum a_i=m/2\), and \(0\le r\le m/2\). Thus one can count fixed lattice points by enumerating integer \(x\) constant on the cycles of \(s\), using \(6r=2\sum_i x_i+m\). This gives:

| \(s\) | Fixed counts starting at \(k=0\) | \(F_s(t)\) |
|---|---|---|
| \(e\) | \(1,9,43,139,351\) | \(1+4t+8t^2+4t^3+t^4\) |
| \((12)\) | \(1,5,19,47,97,173,283,431\) | \(1+2t+6t^2+2t^3+t^4\) |
| \((123)\) | \(1,3,7,13,21,31,43,57,73\) | \(1+t+2t^2+t^3+t^4\) |

These counts determine the full series: for cycle lengths \(c_1,\ldots,c_\ell\) and order \(o\), the fixed polytope has dimension \(\ell+1\) and denominator dividing \(o\) by orbit averaging. The table gives \(\ell+2\) counts per residue modulo \(o\). Multiplying the resulting series by \((1-t)^2\prod_i(1-t^{c_i})\) gives the displayed \(F_s\).

The cone over \(P\) is the product of the cone over \(Q\) and the 15-coordinate orthant, with additive height. In the orthant, integer parts contribute the reciprocal determinant; fractional parts in each row are even five-bit masks, with each set bit contributing height \(1/2\). One row therefore has polynomial \(H=1+10t+5t^2\). At trivial column rotation the three-row traces are \(B_s=H^3,H(t)H(t^2),H(t^3)\), respectively. At any nontrivial rotation only the zero mask triple is fixed: going around a row cycle forces its mask to be invariant under a nontrivial five-cycle, and the all-ones mask has odd weight. Hence
\[
\varphi_P[t](s,1)=F_s B_s,\qquad
\varphi_P[t](s,z^j)=F_s\quad(1\le j\le4).
\]

For each of the four nontrivial \(C_5\)-characters, the \(S_3\)-character on its multiplicity space is \(J_s=F_s(B_s-1)/5\). Exact character inner products give:

| \(S_3\)-irreducible | Multiplicities in \(J\), degrees \(0\) through \(10\) |
|---|---|
| Trivial | \(0,2,18,113,351,706,776,527,217,52,7\) |
| Sign | \(0,0,11,75,278,546,642,415,156,32,2\) |
| Standard | \(0,2,29,186,627,1248,1415,939,371,83,8\) |

The trivial \(C_5\)-isotype has character \(J+F\). The trivial, sign, and standard multiplicity polynomials of \(F\) are respectively \(1+2t+5t^2+2t^3+t^4,\ -t^2,\ t+2t^2+t^3\). Thus the sole deficit changes the degree-two sign multiplicity from \(11\) to \(10\). This certifies effectiveness for all irreducibles and all degrees.

**Non-permutation certificate.** In class order \(e,(12),(123)\), the volume traces are \((73728,3072,96)\) at trivial column rotation and \((18,12,6)\) at \(z\). If the volume were \(\mathbb C[X]\), the latter triple would be the permutation character of \(S_3\) on \(X^{C_5}\): since \(s\) and \(z\) commute and have coprime orders, a point is fixed by \(sz\) exactly when it is fixed by both. But the sign multiplicity of that triple is
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
No such \(X\) exists.
