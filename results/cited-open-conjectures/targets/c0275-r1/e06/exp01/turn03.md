REPORT: No counterexample. The exact computations support locality, and the degree argument identifies the local coefficient as \(\beta\) without assuming a half-count convention. The Hochstättler–Welker article (*Math. Z.* **293** (2019), 1415–1430) was not available in the offline sandbox, so I could not verify its theorem number or its printed normalization. The following argument establishes the needed locality independently.

**Exact test.** I used the resolved Pappus configuration in the question, with \(\chi(X,Y,Z)=+\) and a negatively parallel copy \(a\) of \(A\). It has 58 topes, 195 covectors, and 30 nonempty flats. In ten exact integer determinant interpolations, one per variable, every degree was 58. The nonzero flat orders were 10 for \(Aa,B,C,D,E,F\); 12 for \(X,Y,Z\); 2 for each of the eight retained incidence lines, including \(a\) on lines through \(A\); and 13 for the full flat. All 222 pointed face counts agreed individually. In particular, pointing at \(A\) gives
\[
58/2=10+2+2+2+13.
\]
Independently, the deletion–contraction computation checked 26,871 flat-order equations across 13,618 loopless nonempty labeled minors and recovered the same orders.

**Why locality holds.** Write \(C(P)\) for the central determinant, \(f_J=1-b_J^2\), and \(m_P(J)\) for the exponent of \(f_J\). Only *flat support*, not a published multiplicity formula, is needed to start. This support also follows from the supplied Proposition 3.1: in antipodal order the two determinant blocks are \(A\pm b_E A'\), where \(A'\) is the entrywise reciprocal of the positive-tope block. Proposition 3.1, with either sign of the distinguished weight, expresses their inverses using the Betti matrix. Its face-flag denominators allow poles only at \(b_J=\pm1\) for flats \(J\), including the full flat from \(1\pm b_E\). Every irreducible determinant divisor must be a pole of the inverse. Changing one weight’s sign conjugates the central matrix by a diagonal sign matrix, so the two signs have equal orders. The constant term is one. Parallel classes reduce to a single element weighted by the product of their weights.

Now delete \(e\). Each deletion tope has one or two lifts; the double fibers index the contraction topes. In each double fiber subtract \(b_e\) times the positive row from the negative row and divide the result by \(1-b_e^2\). At \(b_e=1\), subtracting the positive column from the negative column produces a block triangular matrix with diagonal blocks \(V(P\setminus e)\) and \(V(P/e)\). Thus
\[
\left.\frac{C(P)}{(1-b_e^2)^{t(P/e)}}\right|_{b_e=1}
=C(P\setminus e)\,C(P/e).
\]
If contraction creates loops there are no double fibers, so its block is empty. In particular \(m_P(\{e\})=t(P/e)\). For nonempty \(S\) avoiding \(e\), exactly two factor labels merge, giving
\[
m_P(S\cup e)=m_{P\setminus e}(S)+m_{P/e}(S)-m_P(S).
\]

Put \(c(Q)=m_Q(E(Q))\), with zero contribution for a looped minor. Induct on flat size to compare the merge equation for a flat \(J\) of \(P\) with the equation for the full flat of \(Q=P|J\). The singleton case was just proved. Take \(e\in J\), \(S=J-e\).

- If \(e\) is not a coloop of \(Q\), \(S\) is not flat in \(P\) or \(Q\). The two surviving terms for \(P\) are exactly \(t(P/J)\) times those for \(Q\), by induction: both \((P\setminus e)/S\) and \((P/e)/S\) give \(P/J\).
- If \(e\) is a coloop of \(Q\) and \(S\ne\varnothing\), the three terms have the same local coefficient \(c(Q|S)\). Its multiplier is \(t((P\setminus e)/S)+t(P/J)-t(P/S)=0\), by the same double-fiber count. This applies to \(Q\) itself as well.

Hence \(m_P(J)=t(P/J)c(P|J)\).

**Why the coefficient is \(\beta\).** The antipodal permutation uniquely contributes the monomial \(\prod_e b_e^{t(P)}\), so \(\deg_{b_e}C(P)=t(P)\) for every \(e\). Independently, partition the positive topes by their largest \(e\)-zero face \(D\). Faces with \(z(D)=J\) are indexed by the \(t(P/J)\) contraction topes. For each such \(D\), restriction identifies its part with the bounded positive topes of \((P|J,e)\): a nonzero local \(e\)-zero face lifts and composes with \(D\) to enlarge it, and every enlargement restricts to such a face. Thus each face contributes exactly \(\beta(P|J)\) positive topes. Comparing the partition with the determinant degree gives
\[
\sum_{J\ni e}t(P/J)c(P|J)
=\frac{t(P)}2
=\sum_{J\ni e}t(P/J)\beta(P|J).
\]
The full-flat multiplier is one. Induction on proper restrictions therefore gives \(c(P)=\beta(P)\), including with parallels.

This closes the central input to the audited affine recursion. In that recursion the proper local infinity factors cancel the corresponding central factors, leaving the numerator of (1). For a finite nonempty flat \(J\), the remaining denominator exponent is \(\beta(M|J)\) times the full-flat term in the pointed count on \(M/J\), namely \(\beta(M/J)\). These are exactly the weights in (1). Corollary 7.1 then gives **(2) for normal crossing affine oriented matroids**, with the published dual Möbius exponent.
