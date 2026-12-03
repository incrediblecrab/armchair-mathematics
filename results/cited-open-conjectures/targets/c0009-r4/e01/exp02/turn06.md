REPORT:

**No counterexample was found.** At \(b=3\) and \(N=\lfloor5(a-1)/2\rfloor\), every single-run Andrásfai blow-up in the table contained a red \(P_a^{\mathrm{alt}}\) in at least one of the two allowed orientations. The searches covered **all positive run widths summing to \(N\) and all host orders** for each listed pair.

| \(k\) | \(a\), in order | Width orbits surviving the clique test, all excluded |
|---:|---|---|
| 3 | 9, 10, 11, 12, 13, 14 | 22, 79, 48, 168, 113, 354 |
| 4 | 9, 10, 11 | 170, 811, 1,152 |
| 5 | 9, 10 | 224, 1,494 |

The clique test is exact as a rejection rule: \(k\) consecutive cyclic labels form a red clique, so total width at least \(a\) already forces the path. For the remaining widths, the endpoint DP tested both orientations. Blue triangles are impossible: their three cyclic gaps would each be at least \(k\), but sum to only \(3k-1\).

**Closest explicit case:** at \((k,a,N)=(3,10,22)\), take host labels \((3,1,5,2,7,4,0,6)\) with respective widths \((1,3,1,4,5,4,1,3)\). Color an edge blue exactly when its labels have cyclic distance at least 3 modulo 8. The longest red alternating path has order **10 in each orientation**. Direct enumeration of the 10-vertex subsets found **26 identity images and 26 reflected images**, so even this threshold case is not a witness. In the original balanced \((3,9,20)\) search, all 95,760 clique-surviving normalized cases had a red alternating path of order **at least 10** in one orientation, one more than required.

At \(k=7,a=9,N=20\), the mirror-position search also excluded all **170** blue perfect-matching representatives with nontrivial rotational symmetry. For the antipodal matching, the minimum over mirror orders of the longest reflective red path was exactly **9**. Aperiodic matchings were not exhausted. The hypothesis is ruled out in the exhaustive ranges above; the evidence is consistent with Conjecture 4.7, not a proof of it.
