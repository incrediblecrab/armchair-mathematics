REPORT:

**No counterexample: the proposed recursion proves (1) for affine oriented matroids with independent weights.** The key point is that the same partition serves twice: it block-diagonalizes the unbounded Gram matrix of \(M\), and it counts the finite-flat exponents after contraction. Neither use requires realizability.

**Exact computation.** On the logged rank-four seed, relabeled \(0,\ldots,7\) with infinity \(0\) and extended successively by \(8=[1^+,0^+]\), \(9=[2^+,0^+]\), the computation checked 1,272 lifts and the signed factor exponents on all 240 pointed flat intervals. The root had 114 feasible topes, 70 unbounded and 44 bounded. At \(b_i=i+1\) for \(1\le i\le9\), the exact \(70\times70\) Gram congruence had zero discrepancy entrywise, and the directly computed integer \(\det V[U,U]\) minus the recursion was zero.

| Maximal infinity face’s zero flat \(F\) | Block order | Local bounded Schur determinant |
|---|---:|---:|
| \(\{0\}\) | 44 | \(1\) |
| \(\{0,1,8\}\) | 12 | \(-240/323\) |
| \(\{0,2,9\}\) | 12 | \(-792/899\) |
| \(\{0,1,2,8,9\}\) | 2 | \(190080/290377\) |

**Why the block identity holds.** For a feasible tope \(P\), compose all faces below \(P\) that vanish at \(0\). They are conformal, so their composition is the unique greatest such face \(G\). Put \(F=z(G)\). Fixing \(G\), every covector \(Y\) of \(M|F\) lifts with outside signs fixed to \(G\): take any covector lift \(\widetilde Y\) and form \(G\circ\widetilde Y\).

In particular, a local feasible tope \(T\) lifts to a tope \(P=(G|_{E\setminus F},T)\). If \(T\) has a nonzero infinity face, lifting that face gives an infinity face of \(P\) strictly above \(G\). Conversely, if \(T\) is bounded, every infinity face below \(P\) restricts to zero on \(F\), hence lies below \(G\). Thus the stratum with zero flat \(F\) is exactly the product of the topes of \(M/F\) and the bounded feasible topes of \(M|F\). The proper \(F\) are precisely the unbounded strata.

Work over \(\mathbb Q(\mathbf b)\). Every local principal Gram matrix is invertible there, since it is the identity at \(\mathbf b=0\). For each bounded local \(T\), subtract its Gram projection onto the unbounded local topes, then lift this residual with \(G\) fixed. Every correction belongs to a stratum with zero flat strictly contained in \(F\), so the change of basis is unitriangular in increasing flat rank.

For a tope \(Q\) in an earlier, distinct stratum \(F'\), we have \(F\not\subseteq F'\). Its infinity face therefore restricts nontrivially to \(F\), making \(Q|F\) locally unbounded. The separator monomial splits over \(F\) and its complement, so the lifted residual pairs to zero with \(Q\). Within the \(F\)-stratum the same splitting gives the Gram block \(C(M/F)\otimes S_F\), where \(S_F\) is the local bounded Schur complement. Since \(\det S_F=D(M|F)^{-1}\), this proves exactly
\[
\det V[U,U]=
\prod_{0\in F\subsetneq E}
\det C(M/F)^{\beta(M|F)}D(M|F)^{-t(M/F)},
\]
with the product over flats.

**Cancellation.** Write \(d_J=1-b_J^2\). The central oriented-matroid Varchenko determinant has exponent \(\beta(N|J)t(N/J)\) on \(d_J\) for each nonempty flat \(J\). Setting \(b_0=0\) in \(C(M)\) gives two copies of the feasible matrix, indexed by opposite topes. Hence \(\det V\) has exponent \(\beta(M|A)t(M/A)/2\) at each nonempty finite flat \(A\).

Now divide the recursion by \(\det V\) and induct on rank, starting with \(D=1\) in rank one. For \(0\in F\subsetneq X\subseteq E\), the central term contributes \(d_{X\setminus F}\) with exponent
\[
\beta(M|F)\,\beta((M|X)/F)\,t(M/X).
\]
For \(X\ne E\), the inductive numerator of \(D(M|X)^{-t(M/X)}\) cancels this term exactly. For \(X=E\), \(t(M/E)=1\), leaving the infinity factor of (1).

For a nonempty finite flat \(A\), put \(N=M/A\). The remaining signed exponent contributed at \(d_A\) is
\[
\beta(M|A)\left[
\sum_{\substack{A\subsetneq F\subsetneq E\\0\in F}}
\beta((M|F)/A)t(M/F)-\frac{t(N)}2
\right].
\]
The sum counts the unbounded feasible topes of \(N\) by the partition just proved; \(t(N)/2\) counts all its feasible topes. Their difference is \(-\beta(N)\). This remains valid for nonsimple \(N\): contraction by a flat is loopless, and simplification retaining \(0\) preserves the covector order, feasibility, boundedness and flat lattice. In the exact test, \(M/1\) had infinity parallel class \(\{0,8\}\), and the bracket was \(14-28=-14=-\beta(M/1)\).

The surviving finite exponent is therefore \(-\beta(M|A)\beta(M/A)\), exactly the denominator exponent of (1). No global sign or weight specialization is needed.
