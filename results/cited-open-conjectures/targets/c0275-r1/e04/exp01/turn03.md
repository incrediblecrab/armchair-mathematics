REPORT:

**The central-exponent hypothesis holds, including for parallel elements. No counterexample to (2) emerged.** The two factors of \(1/2\) count different things: one converts a two-sided tope count into the multiplicity of a fixed face; the other comes from splitting the central matrix into two affine blocks.

The relevant source is Hochstättler–Welker, *The Varchenko determinant for oriented matroids*, Math. Z. **293** (2019), 1415–1430, main determinant theorem. No primary-source copy was available offline to verify its internal theorem number. In the symmetric-weight, face-count formulation, fix a covector \(D\) with nonempty zero set \(J\), and \(e\in J\). Its multiplicity is
\[
m_D=\tfrac12\#\{T:\text{the largest }Y\le T\text{ with }Y(e)=0\text{ is }D\}.
\]
It is **not** half the number of all topes above \(D\).

Indeed, restriction to \(J\) bijects topes above \(D\) with topes of \(P|J\): the inverse fills the zeros of \(D\) with the local signs. Under this bijection, a strict extension \(D<Y\le T\) with \(Y(e)=0\) corresponds exactly to a **nonzero** local \(e\)-zero face below \(T|J\). Thus the counted topes with \(T(e)=+\) are precisely the bounded topes of \((P|J,e)\), numbering \(\beta(P|J)\). The negative side has the same count by \(T\mapsto D\circ(-T)\), which preserves \(D\). Parallel or antiparallel copies do not change this argument: simplification retaining \(e\) preserves the face order and characteristic polynomial. There are exactly \(|T(P/J)|\) choices of \(D\), giving exponent \(\beta(P|J)|T(P/J)|\). For \(D=0\), \(P/E\) has **one** empty tope, so the exponent is \(\beta(P)\).

**Exact certificate.** Take the ordered forms \((x,-x,y,x+y,x-y,z,x+z,y+z)\), indexed from 0, with \(J=\{0,\ldots,4\}\) and \(g=5\). The contraction \(P/J\) consists of three parallel elements. For each \(D=(0,0,0,0,0,\delta,\delta,\delta)\), \(\delta=\pm1\), the counted topes at \(e=0\) are exactly
\[
(s,-s,t,s,s,\delta,\delta,\delta),\qquad s,t\in\{\pm1\}.
\]
Enumeration gave \((2,2)\) for **every** \(e\in J\), and \((4,4)\) at \(D=0\) for every \(e\in E\). At weights \((X,2,3,5,7,11,13,17)\), the central determinant had root \(X=1/210\) of order **4**; after setting \(b_g=0\), the positive affine block had order **2**. These are exact polynomial multiplicities, certified at 33 and 17 integer nodes against degree bounds 32 and 16. The nonrealizable Ringel seed with an antiparallel copy of 0 and a parallel copy of 2 also matched: its nine rank-one flats had exponent 16 each, its 36 rank-two flats exponent zero, and its full flat exponent 21.

In general, at \(b_g=0\) the opposite-sign blocks vanish and antipodal relabeling identifies the two diagonal blocks. Factors with \(g\in J\) become 1; for \(g\notin J\), the topes of \(P/J\) pair antipodally, so the surviving exponent is even. Taking the square root with constant term 1 gives affine exponent \(\beta(P|J)|T(P/J)|/2\). This settles the central input to the proposed recursion, not independently the rest of the proof of (1).
