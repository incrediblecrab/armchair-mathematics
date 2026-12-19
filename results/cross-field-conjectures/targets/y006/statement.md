“Whether it can vanish at a kernel vector is not known.” (§11.4, p. 47, after Theorem 11.12)

- **Determinant condition (Theorem 11.12):** “Let \(\phi\) be a hyperbolic word and \(\alpha\) the Bethe class of Theorem 11.6 at \(v\in K_{\mp}\), with \(f(m_t)\ne0\) for every tetrahedron and \(\det(F+D_R)\ne0\) on every \(R\)-run. The last is the non-degeneracy condition; it holds in every case computed.”
- **Word and run (§§1.2, 2.2):** “\(L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad R=\begin{pmatrix}1&0\\1&1\end{pmatrix}\)” “Throughout, a word is a cyclic word in \(L,R\) containing at least one of each, so that \(\phi\) is hyperbolic; a run is a maximal block of consecutive equal letters of the cyclic word, so that \(L\)-runs and \(R\)-runs alternate and are equal in number, \(n_R\) say; \(r=\#L+\#R\) is its length, and \(\lambda=\lambda(\phi)>1\) the stretch factor.”
- **Sectors and kernel vectors (§§1.2, 11.2):** “The two metric groups are \(A_{\mp}=\operatorname{coker}(\phi\mp1)\), of orders \(|\operatorname{tr}\phi\mp2|\)” “For the sector \(A_{\mp}\), with \(N=|A_{\mp}|\), let
  \[
  K_{\mp}=\{v\in(\mathbb Z/N)^2:(\phi\mp1)v\equiv0\},
  \]
  whose elements are the kernel vectors of the sector.”
- **Slopes and pairing (§11.2):** “the word is read as a sequence of Farey flips starting from the basis \((e_1,e_2)\), the tetrahedron \(\Delta_t\) of the \(t\)-th flip having a kept slope \(k_t\) (\(a\) for an \(L\)-flip \((a,b)\mapsto(a,a+b)\), \(b\) for an \(R\)-flip \((a,b)\mapsto(a+b,b)\)), the middle slope \(m_t=a+b\)” “Write \(\langle v,e\rangle=\det(v,e)\) for \(v,e\in\mathbb Z^2\).”
- **Shapes at the kernel vector (Theorem 11.6):** “Put
  \[
  f(e)=\sin\frac{\pi\langle v,e\rangle}{N}\qquad(e\in\mathbb Z^2),
  \]
  and suppose \(f(m_t)\ne0\) for the middle slope \(m_t\) of every tetrahedron \(\Delta_t\), \(t=1,\ldots,r\). Then, with \(k_t\) the kept slope of \(\Delta_t\),
  \[
  x_t=\frac{f(k_t)^2}{f(m_t)^2}\quad(L\text{-flip}),\qquad
  x_t=1-\frac{f(k_t)^2}{f(m_t)^2}\quad(R\text{-flip}),\qquad t=1,\ldots,r,
  \]
  with \(z_t=x_t^{-1/Q_t}\) on either branch, solves the Bethe equations (11) at \(\epsilon=0\).”
- **Fan matrix \(F\) (§10; Appendix B):** “By Theorem 5.1 the block \(K_{RR}\) is the direct sum over the \(R\)-runs of the fans \(F_b=(2\min(i,j))_{i,j=1}^b\).” “We write \(F\) for \(F_b\) when the run is understood”
- **Diagonal block \(D_R\) and charges (§§10, 4.2):** “Let \(D=\operatorname{diag}\bigl(Q_a^2x_a/(1-x_a)\bigr)\), the diagonal by which the Hessian of the twisted superpotential differs from \(K\), with blocks \(D_R,D_L\) on the \(R\)- and \(L\)-sites.” “For every word we take \(Q_a=2\) at each \(L\)-tetrahedron and \(Q_a=1\) at each \(R\)-tetrahedron”
