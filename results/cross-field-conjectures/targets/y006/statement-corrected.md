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


Added by a person on December 4, 2026, after reading the statement on the rendered page (arXiv:2610.18512v1, PDF p. 47, Section 11.4 after Theorem 11.12; Theorem 11.6, stated on PDF p. 41; the fans F_b and the diagonal D_R, PDF p. 35; kernel vectors, PDF p. 39; slopes, PDF p. 40). The paper assumes the determinant condition in Theorem 11.12, reports that it held in every case computed, and says only that it is not known whether the determinant can vanish at a kernel vector. The statement tested here is our universal reading, that it never does: for every hyperbolic cyclic word φ in L and R (containing both letters), each sector A_∓ with N = |tr φ ∓ 2|, and every kernel vector v ∈ K_∓ = {v ∈ (ℤ/N)² : (φ ∓ 1)v ≡ 0} such that f(m_t) = sin(π⟨v, m_t⟩/N) ≠ 0 for the middle slope m_t of every tetrahedron of the word (the solutions of Theorem 11.6), the matrix F_b + D_R is nonsingular on every R-run, where b is the length of the run, F_b = (2 min(i, j))_{i,j=1}^{b}, and D_R = diag(Q_t² x_t/(1 − x_t)) over the R-sites of the run, with Q_t = 1 at R-tetrahedra and x_t = 1 − f(k_t)²/f(m_t)² at an R-flip, k_t being the kept slope; so the diagonal entries are f(m_t)²/f(k_t)² − 1. The slopes are read from the word as Farey flips starting from the basis (e_1, e_2), with ⟨v, e⟩ = det(v, e). A counterexample is one explicit word, sector, kernel vector and R-run on which det(F_b + D_R) = 0 exactly, with ⟨v, m_t⟩ ≢ 0 (mod N) checked for every tetrahedron of the word and the squared sines represented exactly, for instance in ℚ(cos(2π/N)). It would answer the paper's question affirmatively; it would not contradict Theorem 11.12, which assumes the determinant is nonzero.
