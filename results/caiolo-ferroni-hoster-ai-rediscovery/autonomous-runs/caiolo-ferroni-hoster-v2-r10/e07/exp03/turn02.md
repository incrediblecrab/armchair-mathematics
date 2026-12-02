REPORT:
**No counterexample among the 243 ternary gain assignments.** They give 45 distinct gamma cubics \(G\); the 32 assignments in \(\{0,1\}^5\) give 19. Every tested dual Chow polynomial has seven distinct, strictly negative zeros. This rules out the proposed cube family, not a counterexample to Conjecture 7.3 elsewhere.

The same two rational numbers separate the three roots of every cubic. These are exact extrema over all 243 assignments:

| Quantity | Minimum | Maximum |
|---|---:|---:|
| \(G(0)\) | 218 | 685 |
| \(729G(-1/9)\) | −710299 | −179411 |
| \(8G(-1/2)\) | 123528 | 432962 |
| \([t^3]G\) | 196844 | 646084 |

Thus \(G\) has one root in each of \((-\infty,-1/2)\), \((-1/2,-1/9)\), and \((-1/9,0)\). Under \(H^*(x)=(1+x)^7G(x/(1+x)^2)\), each gives two distinct negative reciprocal roots; the seventh root is \(-1\).

For each assignment I ranked all \(2^{14}\) edge subsets by the signed-cycle test, extracted the flats, and computed \(H^*\) by the defining kernel-inversion recurrence. The two square perimeters together had rank seven in every case, while the full set had rank eight. The **minimum cubic discriminant**, \(11081521071234988064\), occurred with all five variable gains zero. Independent column elimination over \(\mathbb F_3\) reproduced every subset rank for that assignment and gave, in ascending coefficient order,
\[
G=(218,25005,209324,196844),\qquad
H^*=(218,26531,338927,1082496,1082496,338927,26531,218).
\]
