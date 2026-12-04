REPORT:

**No counterexample at \(N=57\).** The benchmark \(1+24n\), \(0\le n<57\), has exactly 12 square roots: \(1,5,7,11,13,17,19,23,25,29,31,35\). No progression with 13 hits was reconstructed.

**Placement-level overlap:** After the independently rebuilt four-index cuts, 283,004 placements remained. The symmetric six-index cuts removed 133,896; the three named historical cuts removed 1,358. Their intersection was 602, so the combined removal was **134,652**, counting translations and reflections. I did not recover the historical 115-pattern list, so these are not counts against its 224 placements.

The sharper result is on the **100 placements** with no repeated four-index model of certified rank upper bound one. Symmetric cuts removed four; two more required 12 squares in 51 terms, contradicting the known \(Q(51)=11\). Of the remaining 94 placements, 88 contained a short five-index block with both quotient ranks certified one. Extending those blocks by a sixth index and using primes forced by the *full* pattern excluded **82 further placements after overlap**. All 24 placements containing the leading block \((0,1,4,10,14)\) were excluded.

One reproducible exclusion accounts for 18 of the 82. The index masks `6940121957944339` and `14083094710583879` force \(17\mid q\) and contain \((0,1,4,10,14,47)\) up to translation and reflection. With \(a_0\) the term at the block origin, set \(X=6580q/a_0\). The six squares give a point on
\[
Y^2=(X+6580)(X+1645)(X+658)(X+470)(X+140).
\]
Split descent gives Jacobian rank at most \(23-18-4=1\). For \(D=[(0,21648200)-\infty]\), the reduction has \(\#J(\mathbf F_{17})=400\), and the jet determinant testing \(401D\) against the curve is \(153\bmod 289\). Its valuation is exactly one: the rank-one direction is transverse, so the two forced disks contain only the marked points at \(X=0\). Neither gives \(q\ne0\).

**Twelve placements remain unresolved in this cohort:** masks `23679108194025619` and `27171165726605335`, each with three translations and two orientations. Set bit \(i\) denotes required square index \(i\). These are index requirements, not progressions. The overlap-first approach looks promising for exclusions; the evidence favors equality but does not establish \(Q(57)=12\).
