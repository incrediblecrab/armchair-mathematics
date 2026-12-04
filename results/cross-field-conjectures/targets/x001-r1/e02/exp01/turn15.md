REPORT:

**No \(4\times m\) counterexample exists.** The proposed reduction to eight Bob settings is valid, and the exact certificates cover every resulting representative. For every nonzero real \(4\times m\) matrix,
\[
\max_{U,V}\frac{\|U^TMV\|_F}{\beta_C(M)}=1.
\]
Thus this counterexample search is exhausted, not merely numerically unsuccessful. By transposition and the paper’s result for at most three settings, a counterexample to Eq. (20) would require **both \(n,m\ge5\)**. Those sizes were not tested.

**Finite reduction.** The exact minors of triples of Alice sign vectors gave precisely the 20 proposed chamber rays modulo negation. Splitting a column along rays of its chamber preserves every classical sign score and cannot decrease the Bob-optimized projected score. The latter is linear in the ray weights for fixed Alice vectors and projection, so a violating maximum would occur at a vertex of \(P\). Exact enumeration gave **988 vertices in 27 signed-row-permutation orbits**. The orbit counts for support sizes \(0,\ldots,8\) were \(1,2,4,3,5,2,4,4,2\), leaving 17 representatives with at least four columns.

**Continuous certificate.** An extreme four-setting Alice Gram matrix has rank at most two. After singular-value decomposition and Bob optimization, the exact target for each representative \(M\), with columns \(h_j\), was therefore
\[
F_M(t):=\frac1{\beta_C(M)}\max_U\sum_j
\bigl\|\operatorname{diag}(1,t)U^Th_j\bigr\|_2
\ \le\ \sqrt{1+t^2},\qquad 0\le t\le1.
\]
The free-angle numerical search found no excess, but the exclusion uses two exact checks:

- **\(1/128\le t\le1\):** All 17 representatives passed all 19 rational endpoints in turn 13. Rational outer polygons enclosed the Alice unit disk, so checking polygon vertices bounded unrestricted directions. On each of the 18 intervals, both endpoint bounds lay below the *same* affine function \(c+st\), with \(c^2+s^2=1\). Convexity of \(F_M\) and Cauchy–Schwarz then certify the entire interval.
- **\(0\le t\le1/128\):** Seven representatives (IDs 15, 16, 18, 21, 24, 25, 26) had exact Schur-complement certificates giving \(F_M(t)\le1+\tfrac{499}{1000}t^2\le\sqrt{1+t^2}\). For the two optimized certificates, floating point proposed the coefficients; integer Gram residuals verified positivity at both endpoints of an affine matrix pencil. Five further representatives reduced to entry or CHSH bounds, and the last five were exact sums of signed embeddings with additive classical bounds. Turns 12 and 14 give the certificates and decompositions.

**Exact equality example, not a violation.** For
\[
M=\begin{pmatrix}
0&1&1&1&1\\
1&-1&-1&0&1\\
1&1&1&-1&0\\
0&-1&1&0&0
\end{pmatrix},
\]
all eight values of \(\|s^TM\|_1\) with \(s_1=1\) equal \(6\). Taking one-dimensional unit vectors \(U=(1,-1,-1,-1)^T\) and \(V=(-1,1,1,1,1)^T\) gives \(U^TMV=6\), hence \(\|U^TMV\|_F^2=\beta_C^2=36\). More generally, maximizing classical signs always attain equality once the upper bound is established.
