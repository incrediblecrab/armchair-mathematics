REPORT:

**The hypothesis gives a counterexample to Stapledon’s Conjecture 12.2.** The proposed 106-dimensional polytope has an effective \(\varphi[t]\), but if \(\varphi[1]\) were the character of a permutation \(G\)-set \(X\), the reflection-sign character would have multiplicity **\(-5400\)** in \(\mathbb C[X^z]\).

**Explicit polytope.** Let \(D=\langle r,s\mid r^5=s^2=1,\ srs=r^{-1}\rangle\), \(G=D\times C_3\), and \(z\) generate \(C_3\). Take the 16-element \(G\)-set
\[
A=D\ \sqcup\ \bigl((D/\langle r\rangle)\times C_3\bigr),
\]
with each summand acted on by left translation through its indicated quotient of \(G\). Use the lattice
\[
(\mathbb Z^A\oplus\mathbb Z)\ \oplus\ (\mathbb Z^{29}\oplus\mathbb Z)^3
\]
with height \(\sum_{a\in A}x_a+h_1+h_2+h_3\), where \(h_j\) is the last coordinate of the \(j\)-th 30-dimensional block. Take the convex hull of these vertices, with all unlisted blocks zero:

- In the first block, \((e_a,0)\) and \((e_a,1)\) for every \(a\in A\).
- In each of the three other blocks, \((e_i,1)\) for \(1\le i\le29\), and \((-\mathbf1,1)\).

\(G\) permutes the \(A\)-coordinates and fixes all others. This is the free join in the hypothesis, full-dimensional in its height-one hyperplane.

**Exact effectiveness certificate.** For the cycle lengths \(L_g\) of \(g\) on \(A\), the fixed simplex series is \(S_g=\prod_{\ell\in L_g}(1-t^\ell)^{-1}\). The interval gives \(k+1\) choices in degree \(k\), so the prism series is \(S_g+tS'_g\), and its determinant factor is \((1-t)/S_g\). Each joined simplex contributes \(U=1+t+\cdots+t^{29}\): its homogeneous vertex matrix has determinant of absolute value 30, and its half-open fundamental parallelepiped contains the 30 lattice points \((0,j)\), \(0\le j<30\). The join multiplies the numerators because its cone and lattice are direct products. Hence
\[
\varphi[t](g)=U^2B_g(t),\qquad
B_g(t)=(1-t^{30})\left(1+\sum_{\ell\in L_g}\frac{\ell t^\ell}{1-t^\ell}\right)
=1+\sum_{k=1}^{29}|\operatorname{Fix}_A(g^k)|t^k+15t^{30}.
\]

The exact cycle types used in the computation are below; exponents denote numbers of cycles.

| \(g=(d,z^c)\) | \(d=1\) | \(d\) a reflection | \(d\ne1\) a rotation |
|---|---|---|---|
| \(c=0\) | \(1^{16}\) | \(2^8\) | \(1^6\,5^2\) |
| \(c=1,2\) | \(1^{10}\,3^2\) | \(2^5\,6^1\) | \(3^2\,5^2\) |

For reproducibility, let \(\mathbf B_c\) be the row of three \(B_g\)'s in that column order. For \(j\) joined simplices, the multiplicity polynomial of \(\tau\boxtimes q\) is
\[
\frac{U^{j-1}}{30}\,w_\tau\cdot(\mathbf B_0+\lambda_q\mathbf B_1).
\]
Here \(w_\tau=(1,5,4),(1,-5,4),(2,0,-2)\) for the trivial, reflection-sign, and either two-dimensional \(D\)-character, respectively; \(\lambda_q=2\) for the trivial \(C_3\)-character and \(-1\) otherwise. Taking the minimum coefficient over degrees \(0\) through \(30+29(j-1)\) gives:

| Irreducible character | \(j=1\) | \(j=2\) | \(j=3\) |
|---|---:|---:|---:|
| Trivial | 1 | 1 | 1 |
| Reflection-sign, trivial on \(C_3\) | \(-4\) | \(-2\) | 0 |
| Each of the other ten irreducibles | 0 | 0 | 0 |

Thus one and two copies fail in degree 2, whereas **all 89 coefficients for three copies are effective**.

**Nonpermutation certificate.** Evaluating the formula for \(B_g\) at 1 gives \(\varphi[1](g)=30^3\,|L_g|\). If this were the permutation character of \(X\), then \(X^z\) would be a \(D\)-set with character \(d\mapsto\varphi[1](d,z)\): since \(|d|\) is coprime to 3, a point is fixed by \((d,z)\) exactly when it is fixed by both \(d\) and \(z\). The second row of the cycle table gives cycle counts \(12,6,4\). The reflection-sign multiplicity in this putative \(D\)-set is therefore
\[
\frac{30^3}{10}\bigl(12-5\cdot6+4\cdot4\bigr)=-5400.
\]
No finite \(D\)-set has such a character, so \(\varphi[1]\) is not a permutation representation.
