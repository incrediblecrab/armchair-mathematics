REPORT:

**No counterexample exists in this family.** Every subdivision of the two squares, four spokes, and cap diagonals \(A_0A_2,B_1B_3\) with odd girth at least \(2k+3\) satisfies \(\chi_f(G)\le(2k+1)/k\). The computation covers all \(k\ge2\) and arbitrary asymmetric path lengths; \(k=1\) follows from Grötzsch’s theorem. This rules out the proposed cap incompatibility, not counterexamples on other planar cores.

The core has 68 simple cycles. Its \(2^{14}=16{,}384\) labeled edge-parity patterns reduce to 27 signatures under vertex switching and the eight core automorphisms. For each signature I enumerated, by exact integer double description, the cone
\[
h\ge0,\qquad N\ge7h,\qquad L_e\ge h,\qquad L(C)\ge N\quad\text{for every signature-odd cycle }C.
\]
At \(h=1,\ N=2k+3\), this is a relaxation: it contains every eligible subdivision, without requiring integral or parity-correct lengths. **All 21,251 vertices and all 1,680 recession rays passed.** The primitive vertex counts by \((h,N)\) were \(20{,}729\) at \((1,7)\), \(78\) at \((1,8)\), and \(444\) at \((2,14)\). Although the only normalized vertex levels were \(N/h=7,8\), checking the rays covers unbounded \(k\).

The certificates were explicit terminal color sets, not floating-point LP decisions. At each generator, put \(Q=N-2h\). For \(Q>0\), the search found an assignment of \(Q-h\) consecutive slots to each terminal on a circle of \(2Q\) slots, each of mass \(1/2\). Switching a terminal shifts its slots by \(Q\). For all four switch choices at each edge, I directly counted disagreement mass on even edges and agreement mass on odd edges; every count was at most \(L_e\). The \(Q=0\) rays use zero mass.

For any eligible integer instance, a nonnegative rational combination of these certificates gives total mass \(2k+1\) and membership mass \(k\) at every terminal. Clear denominators by \(M\). If two endpoint sets overlap in \(t\) colors, the verified edge inequality says \(kM-t\le ML_e/2\) for an even path, or \(t\le M(L_e-1)/2\) for an odd path. Two steps can replace up to \(M\) colors: the union of the old and new sets leaves at least \(kM\) colors for the intervening vertex. Thus an even path can reach the target set, and an odd path can remove its overlap before the final edge. The private path interiors extend independently, giving an actual \(((2k+1)M:kM)\)-coloring as required by the definition.
