REPORT:

**The proposed \(52\)-dimensional polytope is a counterexample to Stapledon’s Conjecture 12.2.** At \(m=2^{1000}\), every irreducible of \(G=S_3\times C_{35}\) has strictly positive multiplicity in each degree \(1,\ldots,52\) of \(\varphi[t]\). Nevertheless, if \(\varphi[1]\) were a permutation character, an associated \(S_3\)-set would have sign multiplicity **\(-1\)**.

**The object.** Let \(u=(1,1,1)\) and take the polytope of Example 9.1,
\[
Q=\operatorname{conv}\bigl(\{(0,0,0,1)\}\cup
 \{(-e_i,-1),(u-e_i,-1):1\le i\le3\}\bigr)\subset\mathbb R^4.
\]
Write \(A(n)=\{x\in\mathbb Z^n:\sum x_i=0\}\) and \(L=A(3)\otimes A(5)\otimes A(7)\). Let \(R\subset L_{\mathbb R}\) be twice the convex hull of all \(a\otimes b\otimes c\), where each factor is a root \(e_i-e_j\), \(i\ne j\), in its respective lattice. Take
\[
P=Q\times 2^{1000}R
\]
at height one in \(\mathbb Z^4\oplus L\oplus\mathbb Z\). The \(S_3\) permutes the first three coordinates of \(Q\) and the letters of \(A(3)\). A generator \(z\) of \(C_{35}\) acts by the simultaneous cycles \((1\,2\,3\,4\,5)\) and \((1\,2\,3\,4\,5\,6\,7)\) on the last two tensor factors. All other actions are trivial.

**Nonpermutation certificate.** The exact fixed counts and numerators for \(Q\) are:

| \(s\in S_3\) | Fixed counts starting at \(k=0\) | \(\varphi_Q[t](s)\) |
|---|---|---|
| Identity | \(1,9,43,139,351\) | \(1+4t+8t^2+4t^3+t^4\) |
| Transposition | \(1,5,19,47,97,173,283,431\) | \(1+2t+6t^2+2t^3+t^4\) |
| Three-cycle | \(1,3,7,13,21,31,43,57,73\) | \(1+t+2t^2+t^3+t^4\) |

These counts come directly from the section of \(kQ\) at \(w=k-d\), namely \(\tfrac d2(-\operatorname{conv}\{e_1,e_2,e_3\}+[0,u])\), counting integer triples constant on the cycles of \(s\). The displayed counts determine the full quasipolynomials: their degrees are at most \(4,3,2\), respectively, and their periods divide \(1,2,3\) by orbit averaging.

For \((s,z)\), the three determinants on \(L\), in table order, are \(\Phi_{35}^2,\ \Phi_{35}\Phi_{70},\ \Phi_{105}\), where \(\Phi_j\) is cyclotomic. Thus \(R^{(s,z)}=\{0\}\) and all three determinants evaluate to \(1\) at \(t=1\). The product fixed-count formula therefore gives
\[
\bigl(\varphi_P[1](e,z),\varphi_P[1]((12),z),\varphi_P[1]((123),z)\bigr)=(18,12,6).
\]
If \(\varphi_P[1]\) were afforded by a \(G\)-set \(X\), these would be the character values of the \(S_3\)-set \(X^z\): since \(|s|\) is coprime to \(35\), a point fixed by \((s,z)\) is fixed separately by \(s\) and \(z\). But the sign multiplicity on \(X^z\) would be
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]

**Effectiveness certificate.** Vary the positive integer dilation \(m\) in \(P_m=Q\times mR\). Checking the tensor eigenvalues for all powers of \(z\) gives only two positive-dimensional fixed sections in \(R\): dimension \(48\) at the identity and dimension \(24\) at \(((12),1)\), up to conjugacy. The latter section is lattice: projecting a doubled generating point \(2v\) gives \(v+(12)v\).

Consequently, at a transposition with trivial cyclic component, the fixed count for \(Q\) is multiplied by an Ehrhart polynomial in \(mk\) of degree \(24\). Multiplication by \(k\) applies \(t\,d/dt\) to the series. Starting with the table numerator over \((1-t)^4(1+t)\), this raises each pole order by at most \(24\); the product determinant \((1-t)^{28}(1+t)^{25}\) clears both. The differentiated series remains proper at infinity, so the resulting numerator has degree at most \(52\). At every other nonidentity class the numerator is simply \(\varphi_Q[t](s)\det(I-tg|_L)\). Thus no coefficients above degree \(52\) remain, and degree zero is trivial.

Fix an irreducible \(\psi\) and a degree \(1\le i\le52\). Its multiplicity \(f(m)=\langle\varphi_{P_m,i},\psi\rangle\) is an integer-valued polynomial of degree at most \(48\). Only the identity contributes to its \(m^{48}\) coefficient, which is
\[
\frac{\dim\psi}{210}\operatorname{vol}_L(R)[t^i]H_{48}.
\]
Here the lattice has covolume one, \(H_0=h_Q^*\), and multiplication of the identity fixed count by \(k^{48}\) gives the exact recurrence
\[
H_{j+1}=t(1-t)H_j'+(5+j)tH_j.
\]
Integer iteration gave \([t]H_{48}=9\), \([t^{52}]H_{48}=1\), and \(\min_{1\le i\le52}[t^i]H_{48}=1\). Hence the top Newton difference \(\Delta^{48}f(1)\) is a positive integer, at least \(1\).

Finally, at \(m=1,\ldots,49\), the coordinate boxes for \(kQ\) and \(kmR\), for \(k\le52\), give the uniform bound
\[
|f(m)|\le B=2^{54}\,105^4\,10193^{48}<2^{720}.
\]
Indeed, \(R\subset[-2,2]^{48}\) in tensor products of the bases \(e_i-e_n\); the determinant coefficients have absolute sum at most \(2^{53}\), and \(\dim\psi\le2\). Thus every lower Newton difference has magnitude at most \(2^{47}B<2^{767}\). At the specified \(m=2^{1000}\), Newton interpolation gives
\[
f(m)\ \ge\ \binom{m-1}{48}-48\cdot2^{767}\binom{m-1}{47}>0,
\]
because \(m-48>48^2\,2^{767}\). This certifies effectiveness at the explicit parameter, independently of the negative sign multiplicity that rules out a permutation representation.
