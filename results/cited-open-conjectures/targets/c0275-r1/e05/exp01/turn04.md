REPORT:
**No counterexample.** The Ringel–\(U_{2,4}\) test gives the exact residual \(0_{70\times16}\), and the independently computed common-face determinant satisfies
\[
\det S_3=[11]_9^{42}[3]_9^{35}[8]_9^6.
\]
The symbolic audit also closes: the recursion proves (1), and hence (2) under normal crossing by Corollary 7.1. The Hochstättler–Welker primary text was unavailable offline, so I could not verify its wording. Below I derive the required central determinant from the supplied Proposition 3.1 instead; the proof does not depend on attributing a particular multiplicity convention to that source.

**Exact diagnostic.** I used the supplied Ringel triple signs, removed its label 9 in the 2-sum, and labeled the surviving sides \(S=\{1,\ldots,8\}\), \(T=\{9,10,11\}\). Explicitly, an increasing four-tuple with three Ringel labels \(a,b,c\) has sign \(\chi_R(a,b,c)\); one with two Ringel labels \(a,b\) has sign \(\chi_R(a,b,9)\); all others have sign zero. I dualized, added the full positive lexicographic extension in increasing label order, and dualized back, calling the new element \(g\). Every feasible cocircuit had four zeros, as required for normal crossing. The central contraction has Ringel as a minor: contract 11 and delete 10.

| Computation | Exact result |
|---|---:|
| Stratum sizes \(O,S,T,\mathcal B\) | \(264,70,16,133\) |
| \(V_{ST}-V_{SO}V_{OO}^{-1}V_{OT}\), \(b_i=1/(i+1)\) | All 1,120 entries zero |
| Largest-\(e\)-zero-face count at the zero covector, by sign at \(e\) | \(133,133\) for every \(e\) |
| Finite singleton \(\{9\}\): central exponent, then affine exponent | \(334,167\) |
| After contracting 9: orders at \(b_{10}=1\) of central \(V\), feasible \(V\), and \(V_U\) | \(74,37,16\) |

The last row tests a cancellation that would be missed by requiring finite flats to be closed in \(M/g\). In the contracted example, \(\{10\}\) is a finite flat, but its closure at infinity is \(\{10,11\}\). That earlier stratum contributes \(16\), leaving \(16-37=-21=-\beta((M/9)/10)\) in the Jacobi quotient. For the independent \(S_3\) check, I enumerated conformal cocircuit compositions below the 133 bounded topes and used integer fraction-free elimination on the resulting common-face matrix. The determinant had 1,701 bits; its difference from the displayed product was zero.

**Symbolic audit.** Write \(t(P)\) for the number of central topes of \(P\), including \(t(\varnothing)=1\), and \(f_J=1-b_J^2\).

1. **The face multiplicity and the two halvings.** Fix a covector \(D\) with zero flat \(J\) and \(e\in J\). Topes above \(D\) are in bijection with topes of \(P|J\): lift a local tope and compose with \(D\). A strict \(e\)-zero extension of \(D\) below such a tope exists exactly when its local tope has a **nonzero** \(e\)-zero face. Indeed, restriction gives one direction, and composing \(D\) with a lift of the local face gives the other. Thus the count for which \(D\) is the *largest* \(e\)-zero face is \(2\beta(P|J)\): the bounded positive local topes and their negatives. There are \(t(P/J)\) choices of \(D\). Partitioning all positive topes by their largest \(e\)-zero face therefore gives
   \[
   t(P)/2=\sum_{J\ni e}\beta(P|J)t(P/J)
   \]
   over flats. This uses the bounded-tope count from §2.3. The half in the **face multiplicity** removes the two local signs. The later half at **\(b_g=0\)** instead comes from two identical diagonal determinant blocks.

2. **Independent proof of the central input.** First take a simple central oriented matroid \(P\) of rank \(d\), pointed at \(e\). On its positive topes let \(A\) be the affine Varchenko matrix, \(A'\) its entrywise reciprocal, and \(L\) the matrix selecting its bounded coordinate vectors. Put \(s=b_{E(P)}\). Proposition 3.1 and the independence of the bounded Betti block from \(b_e\) give
   \[
   (1-s)L^\top(A+(-1)^d sA')^{-1}L=L^\top A^{-1}L.
   \]
   Choose all weights other than \(b_e\) in \((0,1)\). Then \(A\) is positive definite, being a principal submatrix of the tensor product of the two-sign Gram matrices. Set \(U=A^{-1/2}L\) and \(C=(-1)^{d-1}A^{-1/2}A'A^{-1/2}\). Comparing coefficients of \(s\) and \(s^2\) gives \(U^\top C U=U^\top C^2 U=U^\top U\). Since \(C\) is real symmetric, this says \((C-I)U=0\). Hence \(A+(-1)^dA'\) has nullity at least \(\beta(P)\). At \(s=1\) this is one antipodal sector of the central matrix; at \(s=-1\) the sectors exchange.

   Apply this to \(P|J\) for each nonempty flat \(J\). A local nullvector lifts to a nullvector of the **entire** central matrix on each star with zero flat \(J\): pairing with any global tope factors into a fixed outside weight times a local pairing. The \(t(P/J)\) stars have disjoint tope supports. Thus on each hypersurface \(b_J=\pm1\) the generic nullity is at least \(m_J=\beta(P|J)t(P/J)\); the positive choices of the other weights used above are Zariski dense. Rank loss by \(m_J\) modulo the prime \(1\pm b_J\) forces determinant order at least \(m_J\). Consequently \(\prod_J f_J^{m_J}\) divides the central determinant. Its degree in each \(b_e\) is \(2\sum_{J\ni e}m_J=t(P)\) by step 1, already the determinant's upper bound. The constant term is one, proving equality. For loopless nonsimple minors, simplify each parallel class with weight the product of its member weights: the central matrix, the flat correspondence, and the exponents are unchanged.

3. **Why incomparable strata are orthogonal.** Write \(N=M/g\), \(I=E-\{g\}\), \(\hat K=K\cup\{g\}\), \(A_K=(\mathcal M|\hat K,g)\), \(h_K=\beta(M|\hat K)\), and \(t_K=t(N/K)\). For an infinity face \(D\) with zero flat \(\hat K\), its exact stratum consists of lifts of the bounded topes of \(A_K\), by step 1. Subtract from each such local coordinate vector its Gram projection onto the local unbounded vectors, then lift with the outside signs of \(D\). Every subtracted vector lies in a **strictly earlier** stratum: its nonzero local infinity face lifts and composes with \(D\) to enlarge \(D\), strictly shrinking its zero set.

   For a global tope in stratum \(H\) with \(K\nsubseteq H\), its maximal infinity face restricts **nontrivially** to \(\hat K\). Its local tope is therefore unbounded. Pairing it with the lifted residual is a fixed outside weight times a local pairing with an unbounded vector, hence zero. This covers incomparable flats in either ordering. Ordering by increasing size now gives a unitriangular basis change. The diagonal block for \(K\) is the central matrix \(C_K\) of \(N/K\) tensored with the bounded local Schur complement. Writing \(R(A)=\det((V_A^{-1})^{\mathcal B})\), Jacobi gives
   \[
   R(A)=\frac{\det V_U}{\det V_A},\qquad
   \det V_U=\prod_{K<I}(\det C_K)^{h_K}R(A_K)^{-t_K}.
   \]
   The projections exist over the rational function field since their principal Gram matrices are identities at zero weights.

4. **Cancellation.** Induct on \(\operatorname{rk}N\), with rank-zero quotient \(R=1\). For \(H<K\le I\), the central contribution to \(f_{K\setminus H}\) is \(h_H\beta((N|K)/H)t_K\). If \(K<I\), the numerator of the inductive formula for \(R(A_K)\), raised to \(-t_K\), cancels it exactly. The terms \(K=I\) are precisely the infinity numerator of (1). For a nonempty finite flat \(J\) of \(M\), the remaining exponent is
   \[
   -\beta(M|J)\left[\frac{t(M/J)}2-
   \sum_{\substack{K<I\\J\subseteq K}}t_K\,\beta((M|\hat K)/J)\right].
   \]
   Here the first term uses the central determinant at \(b_g=0\). Apply the pointed count of step 1 to \(M/J\) at \(g\): its flats containing \(g\) correspond exactly to the \(\hat K\) containing \(J\). The sum omits only the full-flat term, so the bracket is \(\beta(M/J)\), **whether or not \(J\) is closed in \(N\)**. This gives the denominator of (1) and completes the induction.

Thus the zero residual is not an accident of the chosen weights. The recursion establishes (1) without realizability, and the paper’s Corollary 7.1 gives (2) with the published dual Möbius exponent.
