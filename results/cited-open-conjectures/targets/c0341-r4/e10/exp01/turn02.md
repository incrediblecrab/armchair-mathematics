REPORT:

**The octahedron hypothesis is ruled out.** The exact maximum of the proposed separation objective is **0**. Every octahedron subdivision of odd girth at least 13 has \(\chi_f\le 11/5\). This excludes the core, not counterexamples to the conjecture on other planar graphs.

Write \(p_e=\ell_e\bmod 2\). First suppose every odd core cycle \(C\) satisfies \(\sum_{e\in C}(\ell_e-p_e)\ge10\), where “odd” refers to its subdivided length. Give every edge of chain \(e\) cost \(u_e\). Placing \((\ell_e-p_e)/10\) on one edge of each chain gives a feasible point of the paper’s odd-cycle covering polyhedron. By Proposition 3, there is an odd-cycle edge cover \(B\) of cost at most \(\sum_e u_e(\ell_e-p_e)/10\). Bipartition the graph minus \(B\) and let \(S\) be one side restricted to branch vertices. Every chain defective for \(S\) meets \(B\), and the complement mask has the same defects. Adding the mask inequalities for \(\varnothing,S,\bar S\) with multipliers \(1,5,5\) gives the exact bound
\[
11c+5\sum_v b_v
\;\le\; \sum_e p_eu_e+10\,\mathrm{cost}(B)
\;\le\; \sum_e\ell_eu_e.
\]

**The remaining cases reduce to a finite rim computation.** A simple core cycle uses at most six chains. To violate the condition above, its odd length must be exactly 13 and exactly five chains must be odd. Any other chain joining two vertices of this \(C_{13}\) can copy the rim arc of matching parity: together with the opposite arc it forms an odd cycle, so it is at least as long as the matching arc. Any excess length is filled by backtracks. This settles the case with all six branches on the rim.

With five branches on the rim, the sixth has four spokes to it. Their attachment gaps are three odd lengths and one even length. Putting the even gap last and identifying reflections gives **22 gap representatives**. For each, I tested all \(11^4\) spoke tuples. A pair of spokes passes the odd-girth test exactly when its length sum is at least the rim arc length of matching parity. Lengths above 11 need not be searched: truncation to 10 or 11 preserves parity and cannot create an odd cycle below 13, since any cycle using a truncated chain has at least two other edges.

| Four-spoke rim test | Exact count |
|---|---:|
| Tuples tested | 322,102 |
| Odd-girth safe | 168,004 |
| Safe and map to \(C_{11}\) | 166,816 |
| Safe, no \(C_{11}\) map, but \((11:5)\)-colorable | 1,188 |
| Safe and not \((11:5)\)-colorable | **0** |

The coloring check used integer sets only. Each rim edge misses one color; each color is missed an odd number of times. Thus one color is missed on three edges at odd cyclic gaps, and each other color once. This gives 91 rim patterns up to palette permutation. For each pattern the test tried all 462 hub 5-sets. With endpoint overlap \(z\), a spoke passes exactly when \(\ell_e\ge10-2z\) for even length or \(\ell_e\ge2z+1\) for odd length.

Each successful coloring supplies 11 branch masks, one per color, with marginal 5. A color defective on a chain must be missed on at least one chain edge, so the defect mass is at most \(\ell_e\). Summing those mask inequalities proves the same objective upper bound of zero in every exceptional case. Zero multipliers attain it.
