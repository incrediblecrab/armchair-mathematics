REPORT:

**The Cartesian product at \(L=2^{1024}\) is a counterexample to Stapledon’s Conjecture 12.2.** Every irreducible of \(G=S_3\times C_{35}\) has strictly positive multiplicity in every degree \(1,\ldots,52\) of \(\varphi[t]\). Yet a permutation realization of \(\varphi[1]\) would force the sign representation to have multiplicity \(-1\) on the \(C_{35}\)-fixed subset.

**Explicit polytope.** Put \(u=(1,1,1)\) and take the seed
\[
S=\operatorname{conv}\bigl(\{(0_3,1)\}\cup
\{(-e_i,-1),(u-e_i,-1):1\le i\le3\}\bigr)\subset\mathbb R^4.
\]
Write \(U_a=\mathbb Z^a/\mathbb Z(1,\ldots,1)\), with \(\bar e_i\) the images of the coordinate vectors. Set
\[
W=U_3\otimes U_5\otimes U_7,\qquad
R=\operatorname{conv}\{\pm2\bar e_i\otimes\bar e_j\otimes\bar e_k:
1\le i\le3,\ 1\le j\le5,\ 1\le k\le7\}.
\]
Take \(P=(S\times LR)\times\{1\}\) in the lattice \(\mathbb Z^4\oplus W\oplus\mathbb Z\). The \(S_3\) factor permutes the first three seed coordinates and the coordinates of \(U_3\). The generator \(z\) of \(C_{35}\) acts by simultaneous full cycles on \(U_5,U_7\); all unspecified actions are trivial. The dimension is \(4+48=52\).

**Nonpermutation certificate.** Let \(q_s(t)=\varphi_S[t](s)\) and let \(\Phi_m\) denote the \(m\)-th cyclotomic polynomial. The exact character computations are:

| \(s\) | \(q_s(t)\) | \(\det(I-t(s,z)\mid W)\) | \(\varphi_P[1](s,z)\) |
|---|---|---|---:|
| Identity | \(1+4t+8t^2+4t^3+t^4\) | \(\Phi_{35}^2\) | 18 |
| Transposition | \(1+2t+6t^2+2t^3+t^4\) | \(\Phi_{35}\Phi_{70}\) | 12 |
| 3-cycle | \(1+t+2t^2+t^3+t^4\) | \(\Phi_{105}\) | 6 |

To reproduce the seed counts, write a point of \(kS\) as \((v,w)\) and put \(n=k-w\). Membership is equivalent to \(0\le n\le2k\) and
\[
0\le 2\textstyle\sum_i v_i+n\le3n,\qquad 6\max_i v_i\le 2\textstyle\sum_i v_i+n.
\]
Counting integral points with \(sv=v\) gives the initial sequences
\[
(1,9,43,139,351),\quad (1,5,19,47,97,173,283,431),\quad
(1,3,7,13,21,31,43,57,73).
\]
These determine the three fixed-point series: their quasipolynomial degrees are at most \(4,3,2\), and their periods divide \(1,2,3\), respectively. Multiplication by the seed determinant \(D_s=(1-t)^2\prod_{C\text{ cycle of }s}(1-t^{|C|})\) gives the displayed numerators.

In each row, \(W^{(s,z)}=0\), so the transverse fixed-point count is exactly one at every dilation. All displayed cyclotomic factors equal one at \(t=1\). Thus the last column is independent of \(L\). If \(\varphi_P[1]\) were the character of a permutation action on \(X\), this column would be the \(S_3\)-character of \(X^z\): since \(s\) and \(z\) commute and have coprime orders, a point is fixed by \((s,z)\) exactly when it is fixed by both. But the sign multiplicity of that character is
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]

**Effectiveness certificate.** For \(x=(s,z^a)\), let \(E_x(k)=\#(kR^x\cap W^x)\). The transverse fixed dimensions are \(48\) at the identity, \(24\) at the three elements \((\text{transposition},1)\), and zero at the other 206 elements. This can be checked by counting zero exponents modulo 210 among
\[
b+42ai+30aj,\qquad 1\le i\le4,\quad 1\le j\le6,
\]
where \(b\) runs through \((0,0),(0,105),(70,140)\) for the three seed classes. Each \(E_x\) is a polynomial: in the transposition case \(R^x\) is the convex hull of orbit averages of the doubled generators, which are integral.

With \(\theta=t\,d/dt\), the product fixed-point count gives the exact numerator
\[
\varphi_P[t](x)=D_s\det(I-tx\mid W)\,E_x(L\theta)(q_s/D_s).
\]
At the identity the transverse determinant \((1-t)^{48}\) cancels the extra poles from up to 48 derivatives. At a transposition with \(a=0\), \((1-t^2)^{24}\) does the same at both \(1\) and \(-1\). Elsewhere \(E_x=1\). Thus all numerators are polynomials of degree at most 52: \(q_s/D_s=O(t^{-1})\) at infinity, \(\theta\) preserves this bound, and the full determinant has degree 53.

Fix an irreducible \(\chi\) and a degree \(1\le j\le52\). Its multiplicity \(m(L)\) is an integer-valued polynomial of degree at most 48. Only the identity contributes to its \(L^{48}\) coefficient, which is
\[
\frac{\chi(1)\operatorname{vol}(R)}{210}H_j,\qquad
H_j=[t^j](1-t)^{53}\theta^{48}\!\left(\frac{q_e}{(1-t)^5}\right).
\]
Starting from the coefficients of \(q_e\), update \(h_j\leftarrow jh_j+(b+1-j)h_{j-1}\) simultaneously for \(b=5,\ldots,52\), taking missing entries as zero. The exact result has \(H_1=9,\ H_{52}=1,\ \min_{1\le j\le52}H_j=1\). Hence the leading Newton coefficient \(\Delta^{48}m(1)\) is a positive integer.

Finally, for \(L=1,\ldots,49\), a uniform bound is
\[
|m(L)|\le B=2^{54}107^4\,10389^{48}<2^{800}.
\]
Indeed, only lattice counts at \(k\le52\) enter; the seed coordinates are bounded by \(k\) and the transverse coordinates by \(2Lk\) in the tensor basis. The determinant coefficients have absolute sum at most \(2^{53}\), and \(|\chi(x)|\le2\). Consequently \(|\Delta^r m(1)|\le2^rB<2^{848}\) for \(r<48\). At the specified \(L=2^{1024}\), Newton expansion gives
\[
m(L)\ \ge\ \binom{L-1}{48}-48\cdot2^{848}\binom{L-1}{47}>0,
\]
since the ratio of the two binomial coefficients is \((L-48)/48\). This covers every positive degree; degree zero is the trivial character. Thus effectiveness holds at the explicit parameter while the fixed-subset obstruction remains \(-1\).
