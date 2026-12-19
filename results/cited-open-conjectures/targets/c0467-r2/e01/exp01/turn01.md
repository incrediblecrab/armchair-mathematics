REPORT:

**The proposed 14-dimensional polytope is a counterexample to Stapledon’s Conjecture 12.2.** Its equivariant \(H^*\)-polynomial is effective, but if its volume were the permutation character of a \(G\)-set \(X\), the \(S_3\)-set \(X^{C_5}\) would have sign multiplicity \(-1\).

**Construction.** Let \(G=S_3\times\langle z\rangle\), with \(z\) of order five, and \(u=(1,1,1)\). Take
\[
Q=\operatorname{conv}\bigl(\{(0,1)\}\cup
\{(-e_i,-1),(u-e_i,-1):1\le i\le3\}\bigr),
\qquad
L=\mathbb Z^{10}+\left\{\tfrac13(a,-a):a\in\mathbb Z^5,\ \sum_i a_i\equiv0\pmod3\right\}.
\]
In the lattice \(\mathbb Z^5\oplus L\), with coordinates \((x,w,h;y)\) and height \(h+\sum_jy_j\), set
\[
P=\operatorname{conv}\bigl(\{(x,w,1;0):(x,w)\in Q\}
\cup\{(0,0,0;e_j):1\le j\le10\}\bigr).
\]
Here \(S_3\) permutes \(x_1,x_2,x_3\), and odd permutations also exchange the two five-coordinate blocks of \(y\). The generator \(z\) rotates both blocks by one position and fixes \(Q\). This preserves the lattice and height. The two factors have dimensions four and nine, so their free join has dimension fourteen.

**Exact fixed-point computation for \(Q\).** Write \(N_s(k)=\#(kQ\cap\mathbb Z^4)^s\) and \(q=\varphi_Q[t]\). The following table gives enough counts to determine the *entire* series in each class, not just its first coefficients.

| \(s\) | \(N_s(k)\), starting at \(k=0\) | Coefficients of \(q(s)\), degrees \(0,\ldots,4\) |
|---|---|---|
| \(1\) | \(1,9,43,139,351\) | \(1,4,8,4,1\) |
| \((12)\) | \(1,5,19,47,97,173,283,431\) | \(1,2,6,2,1\) |
| \((123)\) | \(1,3,7,13,21,31,43,57,73\) | \(1,1,2,1,1\) |

To reproduce the counts, enumerate \(x_i,w\in[-k,k]\cap\mathbb Z\), with \(x_i\) constant on each cycle of \(s\). Put \(B=2\sum_i x_i+k-w\); count the point exactly when
\[
0\le B\le3(k-w),\qquad 6\max_i x_i\le B.
\]
Indeed, at \(S=(k-w)/2\) the slice of \(kQ\) consists of \(x=bu-a\) with \(a_i\ge0,\ \sum_i a_i=S,\ 0\le b\le S\), which forces \(6b=B\).

For completeness, if \(s\) has order \(m\) and \(c\) coordinate cycles, \(Q^s\) has dimension \(c+1\) and denominator dividing \(m\): it is the convex hull of the orbit averages of the vertices. Thus \(N_s(k)\) is a quasipolynomial of degree at most \(c+1\) and period dividing \(m\). The table gives \(c+2\) counts per residue class. Multiplying the resulting series by the homogeneous determinant \((1-t)^2\prod_{\ell}(1-t^\ell)\), over cycle lengths \(\ell\), gives the last column.

**Effectiveness certificate.** Let \(\varepsilon,V\) be the sign and standard characters of \(S_3\), inflated to \(G\). The last column gives
\[
q=A-t^2\varepsilon+CV,\qquad
A=1+2t+5t^2+2t^3+t^4,\qquad C=t+2t^2+t^3.
\]
For the simplex factor, taking coordinatewise fractional parts indexes its box points by zero-sum words in \(\mathbb F_3^5\). Each nonzero letter contributes one to height because its two fractional coordinates sum to one. The nonnegative integral parts give the symmetric-algebra series canceled by the simplex determinant. The box counts in heights \(0,\ldots,5\) are
\[
(1,0,20,20,30,10).
\]
Every nonzero word has orbit size ten under rotation and negation: a nonidentity rotation fixes only constant words, of which only zero has sum zero; any negated rotation has fifth power negation, which also fixes only zero.

Let \(U\) be the regular representation of \(G/(A_3\times\{1\})\cong C_{10}\), inflated to \(G\). The join cone is the product of the two cones and the determinants multiply, so
\[
\varphi_P[t]=q\bigl(1+(2t^2+2t^3+3t^4+t^5)U\bigr).
\]
Since \(\varepsilon U=U\), we have \(qU=(A-t^2+CV)U\), effective in every degree. The only negative irreducible multiplicity in \(q\) is one copy of \(-\varepsilon\) in degree two. In that degree the product adds \(2U\), which contains two copies of \(\varepsilon\). This proves effectiveness in all degrees.

**Nonpermutation certificate.** At every \((s,z)\), the regular quotient character \(U\) vanishes. Hence the volume traces at \((1,z),((12),z),((123),z)\) are the row sums of the last column: **\(18,12,6\)**. If \(\varphi_P[1]=\mathbb C[X]\), these would be the character values of \(\mathbb C[X^{C_5}]\) on \(S_3\): since \(s\) and \(z\) commute and have coprime orders, a point is fixed by \((s,z)\) exactly when it is fixed by both. Its sign multiplicity would therefore be
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
No finite \(S_3\)-set has that character.
