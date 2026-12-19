REPORT:

**The proposed recursion holds over \(\mathbb Q(\mathbf b)\), and it proves the sign-corrected identity (1) for every affine oriented matroid in the question.** The key point is that the local projection subtracts only global topes from strictly earlier flats. This gives a unitriangular change of basis, not just a count of the expected block sizes.

**Block elimination.** Write \(A(M)=\det V_{\rm aff}(M)\), \(C(N)=\det V_{\rm cent}(N)\), and \(U(M)\) for the unbounded feasible topes. For a feasible tope \(T\), let \(I(T)\) be the composition of all covectors \(X\le T\) with \(X(0)=0\). They are conformal, so \(I(T)\) is their maximum. It is nonzero exactly when \(T\) is unbounded.

Fix a proper flat \(F\ni0\) and a covector \(X\) with \(z(X)=F\). Its signs outside \(F\) form a tope \(q\) of \(M/F\), and every such \(q\) occurs exactly once. For every feasible tope \(p\) of \(M|F\), extend \(p\) to a covector \(Y\) of \(M\). Then \(T=X\circ Y\) is the tope with signs \((q,p)\). There are two cases:

- If \(p\) is bounded, every infinity covector below \(T\) restricts to zero on \(F\), so is below \(X\). Thus \(I(T)=X\).
- If \(p\) is unbounded, choose a nonzero local infinity covector below \(p\), extend it to \(Z\), and form \(X\circ Z\). This is an infinity covector below \(T\) strictly above \(X\). Thus \(z(I(T))\subsetneq F\).

Order the proper flats containing \(0\) by increasing rank. In the tensor-product representation of the separator Gram matrix, the vector for \((q,p)\) is \(e_q\otimes e_p\): each finite coordinate has Gram matrix \(\left(\begin{smallmatrix}1&b_i\\b_i&1\end{smallmatrix}\right)\). For bounded local \(p\), replace \(e_p\) by its residual after orthogonal projection onto the span of \(U(M|F)\). The projection exists over \(\mathbb Q(\mathbf b)\), since the local principal Gram matrix specializes to the identity at \(\mathbf b=0\). By the second case above, every subtracted vector, tensored with \(e_q\), is an original global tope from a strictly earlier flat.

Now let \(T'\) belong to any earlier flat \(H\ne F\). Since \(F\not\subseteq H\), the covector \(I(T')|F\) is nonzero, vanishes at \(0\), and lies below \(T'|F\). Thus \(T'|F\) is locally unbounded. The new residual is orthogonal to \(T'\), hence also to all transformed vectors in earlier blocks. This handles incomparable flats, including ties in rank.

The change of basis is unitriangular. Its block for \(F\) has Gram matrix \(V_{\rm cent}(M/F)\otimes S_F\), where \(S_F\) is the local bounded Schur complement. Since \(\det S_F=1/D(M|F)\) and its size is \(\beta(M|F)\), Jacobi’s identity gives exactly
\[
D(M)A(M)=\det V_{\rm aff}(M)[U(M),U(M)]
=\prod_{0\in F<E} C(M/F)^{\beta(M|F)}D(M|F)^{-t(M/F)}.
\tag{*}
\]

**Exponent computation.** Put \(\Delta_J=1-b_J^2\), \(t_G=t(M/G)\), and \(\beta_{FG}=\beta((M|G)/F)\). The central oriented-matroid Varchenko determinant formula of Hochstättler–Welker, and its affine specialization, give
\[
 C(M/F)=\prod_{F<G\le E}\Delta_{G\setminus F}^{\beta_{FG}t_G},
 \qquad
 A(M)=\prod_{\varnothing<H,\;0\notin H}
             \Delta_H^{\beta_{\varnothing H}t_H/2}.
\]
Indeed, setting \(b_0=0\) in the central matrix splits it into two identical affine blocks up to reindexing. For \(0\notin H\), exactly half the topes of \(M/H\) are feasible by sign reversal. The constant term \(1\) fixes the square-root sign.

The rank-one base is \(A(M)=D(M)=1\): there is one feasible tope and it is bounded. Parallel or antiparallel elements cause no exception in contractions. Their signs reverse together, so a parallel class \(P\) has effective weight \(b_P\); in rank one its central determinant is exactly \(1-b_P^2\). Simplification preserves the flat lattice, beta invariants, and face order. If the class contains the mark, none of its elements separates feasible topes. Contraction by a flat introduces no loops.

Induct on rank in \((*)\). For each \(0\in F<G<E\), the central factor contributes \(\Delta_{G\setminus F}\) with exponent \(\beta_{\varnothing F}\beta_{FG}t_G\). The inductive numerator of \(D(M|G)^{-t_G}\) cancels it exactly. For \(G=E\) there is no cancellation, and \(t_E=1\), leaving the desired complement exponent \(\beta(M|F)\beta(M/F)\).

Apart from those complement factors, the exponent at a nonempty finite flat \(H\) is
\[
\beta_{\varnothing H}
\left(\sum_{\substack{H<G<E\\0\in G}}\beta_{HG}t_G-\frac{t_H}{2}\right).
\]
The sum is **exactly** \(|U(M/H)|\): apply the maximum-infinity-face partition above to the marked contraction \(M/H\). The subtracted term counts all its feasible topes. The difference is therefore \(-\beta(M/H)\), giving precisely the denominator exponent in (1). No undetermined scalar or sign remains.

**Independent exact check.** For the four lines \(x=0,x=1,y=0,y=1\) with respective weights \(a,b,c,d\), the three infinity-flat blocks have sizes \(4,2,2\). This tests both incomparable flats and parallel classes in \(M/0\). Writing \(\delta(x)=1-x^2\) and \(P=\delta(a)\delta(b)\delta(c)\delta(d)\), recursion \((*)\) gives \(\det V[U,U]=P^2\delta(ab)\delta(cd)\). Independently, the full matrix is \(K(a,b)\otimes K(c,d)\), where
\[
K(x,y)=\begin{pmatrix}1&x&xy\\x&1&y\\xy&y&1\end{pmatrix}.
\]
Its determinant is \(\delta(x)\delta(y)\) and its middle diagonal cofactor is \(\delta(xy)\). The unique bounded tope is the middle interval in each coordinate, so direct inversion gives \(D(M)=\delta(ab)\delta(cd)/P\), exactly the recursion’s quotient. At \((2,3,5,7)\) this is \(595/384\). The grid checks the elimination explicitly; the covector argument is what rules out nonrealizable counterexamples as well.
