REPORT:
**The exhaustive search found no counterexample at \(n=12\): \(g(C_{12}^2)=25\).** Every 25-point set has a positive 12-point zero-sum coefficient. The matching lower witness is \(C_{12}\times\{0,1\}\): its only 12-subsets with height sum zero are the two full rows, and each has horizontal sum \(66\equiv6\pmod{12}\).

Of 12,299,848 affine height-profile classes, 150,206 scored negative and one scored zero. The compatible-partner bound left 61,326 classes, eliminating the zero-score class by the bound rather than by a strict cutoff. Row-sumset and parity constraints reduced these to 213. The modulo-4 occupancy DP left 94,708 labeled refinements in 3,364 symmetry orbits.

For **3,363 orbits**, verified certificates over \(\mathbb F_3\) excluded every lift: a linear combination of the squared nonzero-sum constraints had identically zero left side and nonzero right side. For the **last orbit**, exact prefix DP covered all \(3^{22}=31,381,059,609\) normalized lifts. Every branch forced a zero sum by the fifteenth assigned point. That refinement had 82,618 projected-zero 12-subsets; one explicit lift had exact coefficient 27,199, independently confirmed by meet-in-the-middle counting.

The positive conclusion comes from covering **all** lifts, not from the sampled coefficient. This closes the counterexample search at \(n=12\), but does not settle the conjecture for all \(n\).
