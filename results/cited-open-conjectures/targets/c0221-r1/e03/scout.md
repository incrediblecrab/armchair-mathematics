I don’t know a formal-\(q\) counterexample. Pre-existing constructions give two concrete benchmarks: an explicit classical \((3,3)\) vector for the \(S_6\) test, and classical highest-weight kernel dimensions **\(2,1,1\)** for the three \(S_7\) tests. Neither benchmark by itself proves a loss under deformation.

**1. \(G(2,4)\): test first-order lifting inside each parity sector.** The classical little-group construction for \(C_2\wr S_4\) gives the four projectors
\[
\tfrac14(1+\epsilon(12))(1+\eta(34)),\qquad \epsilon,\eta\in\{\pm1\},
\]
on the ordered residue block. In each projected block, the *original*, unrescaled matrix is linear: \(A(q)=A_0+qA_1\). This allows an exact test over \(\mathbb Q\) before sampling any \(q\): compute the pairing
\[
\ker A_0^\mathsf T\times\ker A_0\longrightarrow\mathbb Q,\qquad
(u,v)\longmapsto u^\mathsf T A_1v.
\]
A single nonzero value certifies formal loss. Indeed, border a nonsingular classical rank-sized pivot \(B\) with row \(u^\mathsf T\) and column \(v\) in the corresponding changed bases. The bordered determinant has linear coefficient \(\det(B)\,u^\mathsf T A_1v\). This tests whether the unequal column weights actually obstruct a lift, rather than merely whether they occur in the matrix. A zero pairing leaves higher-order obstructions open.

**2. \(S_6\): a Specht-polynomial construction gives the degree-nine line explicitly.** Write \(\Delta_I\) for the Vandermonde on \(I\), and set
\[
u=\Delta_{123}\Delta_{456},\qquad f=u(\partial)\Delta_{123456},
\qquad g=\sum_{j=1}^6 y_j\partial_{x_j}^2 f.
\]
Here \(u\) is a Specht polynomial of shape \((2,2,2)\); differentiation against the alternating Vandermonde twists its type by sign, giving \((3,3)\). There is an exact nonvanishing check: in the Fischer pairing,
\(\langle f,\Delta_{123456}/u\rangle=\langle\Delta_{123456},\Delta_{123456}\rangle>0\).
Thus \(f\) is a degree-nine harmonic, symmetric within each triple and odd under triple exchange. Since degree nine exceeds six, some \(\partial_{x_j}^2f\ne0\), so \(g\ne0\). Its classical mixed equations follow directly: applying \(\sum_j\partial_{x_j}^k\partial_{y_j}\) gives \(\sum_j\partial_{x_j}^{k+2}f=0\). This supplies a reproducible \((7,1)\) seed. For the **whole** classical multiplicity at either bidegree, Haiman’s two-alphabet Frobenius formula gives the independent benchmark \(\langle s_{33},\nabla e_6\rangle\); failure of the unchanged seed to be \(q\)-harmonic would not rule out a corrected lift.

**3. \(S_7\): Solomon’s invariant differential forms give exact classical targets.** In exterior mark notation put
\[
d_i=\sum_j\theta_j\partial_{x_j}^{\,i},\qquad
c_s=\sum_j\partial_{x_j}^{\,s}\iota_j,\qquad
\delta=\sum_jx_j\iota_j.
\]
Before imposing \(\ker\delta\), a classical three-mark sign-harmonic basis is \(d_i d_j d_k\Delta_{1\ldots7}\), \(1\le i<j<k\le6\). To see completeness, \(c_0=0\) restricts the marks to the standard representation. Solomon’s invariant-form theorem there gives exterior generators of polynomial degrees \(1,\ldots,6\); passing to coinvariants and applying Vandermonde differential duality gives exactly these vectors for the pure-\(x\) equations. They already satisfy every mixed equation because \(\{c_s,d_i\}=\sum_j\partial_{x_j}^{s+i}\) annihilates the Vandermonde.

On \(x\)-degree \(a\) with three marks, \(\{\delta,d_1\}=a+3\). Hence \(\delta d_1/(a+3)\) projects onto \(\ker\delta\) along \(\operatorname{im}d_1\). The latter is spanned by the basis triples containing \(1\), so the projected triples **not** containing \(1\), with sum \(21-a\), are an explicit highest-weight basis:

| \(a\) | Surviving triples | Classical dimension |
|---:|---|---:|
| 10 | \((2,3,6),(2,4,5)\) | 2 |
| 11 | \((2,3,5)\) | 1 |
| 12 | \((2,3,4)\) | 1 |

Thus for \(a=11\) or \(12\), a **full-column-rank minor** of the deformed matrix on the proposed highest-weight domain would suffice: the classical kernel is exactly one-dimensional, not just known to contain a candidate. I have no such minor.
