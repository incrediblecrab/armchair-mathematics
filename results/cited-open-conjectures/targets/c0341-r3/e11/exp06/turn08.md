REPORT:

**No counterexample to Conjecture 1 was found. The proposed inclusion \(P_4\subseteq P_3+D\) is false.** All eight separated profiles for which I computed matching upper and lower bounds had \(\chi_f=11/5\), below the conjectured \(9/4\) by \(1/20\).

**Explicit separator.** Label the prism triangles \(012\) and \(345\), with vertical edges \(i(i+3)\). For \(i=0,1,2\), join vertex \(6+i\) to \(i,j,i+3,j+3\), where \(j=(i+1)\bmod 3\). In lexicographic order of normalized edges, take
`q = 542111545144211231133`.
On the cycle \(0,1,2,5,3,6,0\), let \(c\) have coefficient \(+1\) on \(01\), \(-1\) on the other five edges, and zero elsewhere. Then \(c\cdot q=5-5=0\). On \(P_3\) the maximum is \(-1\): the box bound is \(4-5\), attained by `442111444144211231133`. On \(D\) the maximum is zero, since a cut crossing \(01\) must cross another cycle edge. Thus \(q\) exceeds the exact lift bound by one.

**Exact coloring certificate.** Replace each edge \(e\) by private paths of lengths \(2q_e\) and \(11-2q_e\). The eleven color masks on terminals, with bit \(v\) denoting terminal \(v\), are `6, 38, 46, 110, 129, 144, 258, 345, 465, 505, 509`. Each terminal receives five colors, and the endpoints of every edge share exactly \(5-q_e\), so the coloring extends along both paths. This certifies \((11:5)\)-colorability and rules out odd cycles shorter than 11. The two paths on any edge form an 11-cycle; unit weights on that cycle give \(W=11,A=5\). Hence the planar graph has odd girth exactly 11 and \(\chi_f=11/5\), with \(4W-9A=-1\), not a violation.

**Search coverage.** The 72,522 signed-cycle directions with attainable box maxima yielded 53,839 distinct explicit outside profiles. Exhausting their saturated faces gave **943,991,856 labeled profile–face incidences**, not distinct profiles. Of these, 5,533,614 survived every single-cut reduction even allowing zero residuals to contract; all admitted exact unscaled \((9:4)\)-colorings. The rest lift from the logged \(k=3\) exclusions.

The remaining case is where one cut crosses every label 5 and no label 1. In that case every profile with at least six labels 5 was cut-reducible. At five labels 5, the search completed 1,470 of 1,547 skeleton orbits; all 4,038 labeled survivors colored \((9:4)\). **Hull separation is therefore real but was not predictive of coloring failure.** The whole core is not excluded: the remaining 77 five-label skeleton orbits and the lower-label-count strata were not exhausted.
