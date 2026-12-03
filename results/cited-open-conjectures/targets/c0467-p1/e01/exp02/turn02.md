REPORT:

**Stapledon’s Conjecture 12.2 is false for \(G=S_3\times C_5\).** The proposed 14-dimensional join at modulus \(3\) has an effective \(\varphi[t]\). If \(\varphi[1]\) were the permutation character of a \(G\)-set \(X\), the \(S_3\)-set \(X^{C_5}\) would have sign multiplicity \(-1\).

**Explicit polytope.** Write \(u=(1,1,1)\), and let \(e_i\) be the unit vectors of \(\mathbb Z^3\). In \(\mathbb Z^5\) with coordinates \((x,w,h)\), take the seed
\[
S=\operatorname{conv}\bigl(\{(0,1,1)\}\cup
\{(-e_i,-1,1),(u-e_i,-1,1):1\le i\le3\}\bigr).
\]
In the lattice
\[
L=\mathbb Z^{10}+
\left\{(a,-a)/3:a\in\mathbb Z^5,\ \sum_i a_i\equiv0\pmod3\right\},
\]
let \(T\) be the convex hull of the ten unit vectors. In \(\mathbb Z^5\oplus L\), set
\[
P=\operatorname{conv}\bigl((S,0)\cup(0,T)\bigr),
\qquad \operatorname{ht}(x,w,h,y)=h+\sum_{j=1}^{10}y_j.
\]
Every vertex has height one, and \(\dim P=4+9+1=14\). The group \(S_3\) permutes the entries of \(x\), fixes \(w,h\), and exchanges the two five-coordinate rows of \(y\) exactly for odd permutations. A generator \(z\) of \(C_5\) rotates both rows one step and fixes the seed.

**Exact numerator certificate.** For the seed, a point \((x,w,k)\) belongs to \(kS\) precisely when \(-k\le w\le k\) and, writing \(r=(k-w)/2\) and \(v=(\sum_i x_i+r)/3\), one has \(0\le v\le r\) and \(x_i\le v\) for every \(i\). Counting integer points with \(x\) constant on the cycles of \(g\) gave:

| \(g\) | Fixed-point counts starting at \(k=0\) |
|---|---|
| \(1\) | \(1,9,43,139,351\) |
| \((12)\) | \(1,5,19,47,97,173,283,431\) |
| \((123)\) | \(1,3,7,13,21,31,43,57,73\) |

These counts determine the whole series: for cycle lengths \(c_1,\ldots,c_\ell\) and \(D=\operatorname{lcm}(c_i)\), the fixed Ehrhart quasipolynomial has degree at most \(\ell+1\) and period dividing \(D\). The table gives \(\ell+2\) values in each residue class. Multiplying each series by its homogeneous determinant \((1-t)^2\prod_i(1-t^{c_i})\) gives, with \(\epsilon,V\) the sign and standard characters of \(S_3\),
\[
q(t)=\varphi_S[t]=1+(2+V)(t+t^3)+(5-\epsilon+2V)t^2+t^4.
\]

The half-open simplex box of \(T\) consists of the words \(a\in\mathbb F_3^5\) of sum zero. Its height is the support size: the two fractional coordinates at each nonzero position sum to one. The zero word is fixed; the other words form free orbits under negation and rotation, with exactly \(2,2,3,1\) orbits in heights \(2,3,4,5\), respectively. Thus, for \(R\) the regular character of \(C_2\times C_5\) inflated to \(G\),
\[
\varphi_P[t]=q(t)\bigl[1+R(2t^2+2t^3+3t^4+t^5)\bigr].
\]
The product follows directly from the definition: the join cone is the product of the two cones, heights add, and the determinants multiply.

This factorization certifies **every coefficient is effective**. Indeed \(R=(1+\epsilon)\operatorname{Reg}_{C_5}\), and
\[
(1+\epsilon)(5-\epsilon+2V)=4+4\epsilon+4V.
\]
Hence every \(Rq_i\) is effective. The only negative multiplicity left by the zero word is the \(-\epsilon\) in degree two, where \(2Rq_0=2R\) supplies two copies of \(\epsilon\).

**Non-permutation certificate.** In \(S_3\) class order \(1,(12),(123)\), evaluation at \(t=1\) gives
\[
\bigl(\varphi_P[1](g,1)\bigr)_g=(1458,12,486),\qquad
\bigl(\varphi_P[1](g,z)\bigr)_g=(18,12,6).
\]
For a \(G\)-set \(X\), the points fixed by \((g,z)\) are exactly the points of \(X^{C_5}\) fixed by \(g\), since \(|g|\) is coprime to \(5\). The second triple would therefore be the permutation character of \(S_3\) on \(X^{C_5}\). But its inner product with sign is
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
It is not even a genuine \(S_3\)-character, ruling out such an \(X\).
