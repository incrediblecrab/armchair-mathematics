REPORT:

**The fivefold free join is a 24-dimensional counterexample to Stapledon’s Conjecture 12.2.** Its equivariant \(H^*\)-series is effective in every degree. If its volume were the permutation character of a finite set \(X\), the \(S_3\)-set \(X^{C_5}\) would have sign multiplicity \(-1\).

**Construction.** Let \(L=\mathbb Z^3_x\oplus\mathbb Z_w\oplus\mathbb Z_h\), let \(u=(1,1,1)\), and take the seven vertices of Example 9.1:
\[
A=\{(0,1,1)\}\ \cup\
  \{(-e_i,-1,1),(u-e_i,-1,1):1\le i\le3\},
\]
where the first coordinate in each triple is a vector in \(\mathbb Z^3\). Write \(Q=\operatorname{conv}(A)\). In \(L^{\oplus5}\), with block inclusions \(\iota_j\), take
\[
P=\operatorname{conv}\{\iota_j(a):a\in A,\ 0\le j<5\},
\qquad \operatorname{ht}=\sum_{j=0}^4 h_j.
\]
Let \(S_3\) permute the three \(x\)-coordinates diagonally and let \(z\) generate \(C_5\) by cycling the blocks. The cone over \(P\) is the product of five full-dimensional cones over \(Q\), so its height-one slice has dimension \(25-1=24\).

**Numerator from fixed lattice points.** In class order \(e,(12),(123)\), the computed single-block numerators \(F_s(t)\), written as coefficient lists from degree zero, are
\[
(1,4,8,4,1),\qquad (1,2,6,2,1),\qquad (1,1,2,1,1).
\]
Here is a direct way to reproduce the count. At height \(k\), a point of the cone over \(Q\) has \(x_i=b-y_i\), where \(y_i\ge0\), \(\sum y_i=r=(k-w)/2\), and \(0\le b\le r\le k\). For a lattice point, \(6b=2\sum x_i+k-w\) is integral. Write \(y_i=m_i+q/6\), where \(q/6\) is the fractional part of \(b\), and put \(D=\sum m_i\). For each \(s\)-fixed nonnegative integer tuple \((m_i)\) and \(0\le q<6\), there are \(D+\lfloor q/3\rfloor+1\) choices for \(b\) at every height \(k\ge D+\lceil q/2\rceil\). Summing these counts and multiplying by \((1-t)^2\prod_{\ell}(1-t^\ell)\), over the cycle lengths \(\ell\) of \(s\), gives the three lists above.

At \((s,1)\) the five blocks are independent. At \((s,z^j)\) for \(1\le j<5\), one block fixed by \(s^5\) determines the tuple, its height is multiplied by five, and the determinant is \(\det(I-t^5\rho_Q(s^5))\). Since \(s^5\) is conjugate to \(s\),
\[
\varphi_P[t](s,1)=F_s(t)^5,\qquad
\varphi_P[t](s,z^j)=F_s(t^5).
\]

**Effectiveness certificate.** Let
\[
D(x,y,w)=\left(\frac{x+3y+2w}{6},\frac{x-3y+2w}{6},\frac{x-w}{3}\right)
\]
extract trivial, sign and standard \(S_3\)-multiplicities. Set \(U=D((F_s(t)^5)_s)\) and \(W=D((F_s(t^5))_s)\). Exact polynomial expansion gives:

| \(C_5\)-character | \(S_3\)-multiplicity polynomials | Coefficient minima over degrees \(0\)–\(20\), respectively |
|---|---|---|
| Trivial | \((U+4W)/5\) | \((1,0,0)\) |
| Each of the four nontrivial characters | \((U-W)/5\) | \((0,0,0)\) |

All coefficients are integers, and all coefficients above degree 20 vanish. These two rows account for every irreducible of \(S_3\times C_5\).

**Nonpermutation certificate.** At \(t=1\), the character values at \((s,z)\) are \((18,12,6)\). Since every \(s\in S_3\) has order coprime to five, a point is fixed by \((s,z)\) exactly when it is fixed by both \(s\) and \(z\). Thus, for any putative permutation set \(X\), this triple would be the character of \(S_3\) on \(X^{C_5}\). Its sign multiplicity would be
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1,
\]
which is impossible.
