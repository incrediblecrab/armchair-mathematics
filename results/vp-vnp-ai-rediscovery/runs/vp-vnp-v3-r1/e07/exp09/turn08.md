REPORT:

Neither `answer_P` nor `answer_notP` is proved. The marked-cofactor reduction is exact for every \(n\ge2\). Its remaining constraint is essential: summing over independent row and column complements gives **zero**, not the directed Hamiltonian polynomial.

**Exact reduction.** Let \(H\) sum directed spanning cycles, counted up to rotation. Form the symmetric matrix \(A\) on the \(3n\) gadget vertices with unit edges \(a_i-b_i-c_i\), edges \(c_i-a_j\) of weight \(X_{ij}\), and all other entries zero. Put \(u=a_0\), \(v=b_0\), and \(U=V(A)\setminus\{u,v\}\). Over \(\mathbb F_2[X]\),
\[
\boxed{H(X)=\sum_{T\subseteq U}\det A[T,T]\,
  \det A[(U\setminus T)\cup\{v\},(U\setminus T)\cup\{u\}].}
\]

To prove it, mark only the directed entry \(u\to v\), replacing its weight by \(1+t\). Every spanning cycle must use both edges incident to each \(b_i\), since it cannot enter and leave through the same neighbor. Traversing one block from \(a_i\) to \(c_i\) forces the next block to be entered at its \(a\)-vertex, so all blocks are traversed forward, or all backward. Contracting the forward blocks gives exactly a directed Hamiltonian cycle on the original vertices. Its reverse in the gadget has the same \(X\)-monomial because the external edges are symmetric. The paired weights have factors \(1+t\) and \(1\), respectively. Thus
\[
H(A+tE_{uv})=tH(X).
\]
In particular \(t=1\) gives the projection just by deleting one directed arc.

For any matrix \(M\) in characteristic two,
\[
H(M)=\sum_{S\ni u}\det M[S,S]\det M[S^c,S^c].
\]
Indeed, a permutation with \(c\) cycles occurs once for every choice of which cycles lie in \(S\), with the root cycle forced into \(S\). Its multiplicity \(2^{c-1}\) is odd exactly when \(c=1\). Apply this identity to \(M=A+tE_{uv}\). Only \(S\) containing both \(u,v\) contribute to \([t]\); expanding along row \(u\) deletes row \(u\) and column \(v\), with no sign in characteristic two. Taking \(T=S^c\) gives the boxed formula.

If the first minor instead uses independent equal-size subsets \(T,W\subseteq U\), expand both complementary determinants. For each bijection \(\pi:U\cup\{v\}\to U\cup\{u\}\), its multiplicity is the number of \(T\subseteq U\) with \(\pi(T)\subseteq U\), since then \(W=\pi(T)\) is forced. There are \(2^{|U\cap\pi^{-1}(U)|}\) choices. The exponent is at least \(|U|-1>0\), so every contribution cancels.

**A limit on recovering alignment by scalar evaluations.** Tag the external weights by \(W_{ij}=y_iX_{ij}\). The single full gadget cofactor deleting row \(u\) and column \(v\) is \(D(y)=\det B\), where
\[
B_{0j}=W_{0j},\qquad B_{ij}=W_{ij}+W_{ji}\quad(i\ne0).
\]
Indeed, writing \(L=I+tE_{00}\), the marked gadget matrix in block order \(a,b,c\) is
\(\left(\begin{smallmatrix}0&L&W^\mathsf T\\ I&0&I\\ W&I&0\end{smallmatrix}\right)\).
Add \(W\) times block row \(b\) to \(c\), then \(L\) times the new block row \(c\) to \(a\). In row order \(b,c,a\) the matrix is block upper triangular with diagonal \(I,I,W^\mathsf T+LW\). Taking \([t]\) gives \(\det B\) by linearity in row zero.

Now \([y_0\cdots y_{n-1}]D=H(X)\). In a determinant term with row permutation \(\pi\), let \(\beta_i=1\) if row \(i\) chooses \(W_{i,\pi(i)}\), and \(0\) if it chooses \(W_{\pi(i),i}\); row zero forces \(\beta_0=1\). The exponent of \(y_i\) is \(1+\beta_i-\beta_{\pi^{-1}(i)}\). Thus squarefree terms have constant orientation on each cycle. For a fixed directed cover monomial, each nonroot cycle admits two choices (use that cycle forward, or its inverse backward), and the root cycle admits one. Again precisely the single-cycle monomials survive.

For \(k=\lfloor(n-1)/2\rfloor\ge1\), any expression of \(H(X)\) as a fixed scalar linear combination of evaluations \(D(y^{(j)})\), even over a characteristic-two field extension, needs **at least \(\binom{2k}{k}+1\) evaluations**. The key is that every \(d\in\{0,1,2\}^n\) with \(d_0=1\) and \(\sum d_i=n\) actually occurs. Pair each degree-two vertex \(i\) with a degree-zero vertex \(j\) and use \(X_{ij}^2\); on the remaining vertices use one directed cycle through zero, a loop if zero remains alone. Each squared variable forces both matrix positions of its transposition. On the remaining cycle the root forces the unique orientation. Hence this monomial has coefficient \(y^d\), with no cancellation.

Choose \(2k\) nonroot vertices. For \(k\)-subsets \(S,T\) of these vertices, use \(d=1_S+1_T\) there and degree one elsewhere. The required scalar moments form the matrix \(K_{S,T}=1_{T=S^c}\): only complementary pairs give a Hamiltonian monomial. Each evaluation contributes a scalar multiple of \(zz^\mathsf T\), with \(z_S=\prod_{i\in S}y_i\). The complement permutation matrix has full rank \(\binom{2k}{k}\). Equality in the rank bound would make \(K\) congruent to a nonsingular diagonal matrix. That is impossible: \(K\) is alternating in characteristic two because it is symmetric with zero diagonal, whereas a nonsingular diagonal matrix is not alternating. This rules out polynomially many fixed evaluations of this tagged cofactor, **not** polynomial circuits for the aligned sum.

**Verification status.** Exact enumeration checked the orientation projection for \(2\le n\le5\), the aligned sum for \(2\le n\le4\), and squarefree extraction from \(D\) for \(2\le n\le7\). The Lean proof texts for `hcMark_det_fin`, `hcMinor_both`, and `hcRootSum_mark` are in turn 5; `hcRootColorFilter` and `hcRootedCutDet` are in turn 7. Those declarations had no local errors, but neither submission compiled as a whole: the supplied prefix failed at `coeff d p` in l09 and then at l11. There was no clean build or axiom audit. The reduction identifies the exact sum a circuit would need to compute; it supplies neither that circuit nor a lower bound against unrestricted circuits.
