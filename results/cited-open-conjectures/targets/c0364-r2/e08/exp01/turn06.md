REPORT:

**Every Littlewood–Richardson triple of width at most four with \(L(1)=3\) has \(L(2)=6\) and \(L(3)=10\), with no height bound.** The proposed \(L(2)=5\) branch has no realizable boundary in this family, and the \(L(2)=6\) branch has no scale-three mismatch.

The exact search covered 5,529 rank-four slack boxes; an independent SAT check found no uncovered case. Symmetry and slack identities reduced these to 866 boxes, of which 760 allowed three base hives. For each such box, let \(t\) be the componentwise maximum of the slack demands of its three base hives and \(u\) its upper bound. Any actual anchor with three hives must have \(t\le s\le u\). At ranks eight and twelve, the perturbation counts at \(t\) and \(u\) agreed in every box. Thus the doubled and tripled counts apply to the **same boundary**.

Exactly two boxes gave \((L(2),L(3))=(5,7)\). Both are infeasible for the same exact reason: at vertex \((2,1)\), the rhombus slacks satisfy \(s_N+s_E=s_S+s_W\), but the three base hives require \(s_N+s_E\ge2\) while the box imposes \(s_S+s_W\le1\). The other 758 boxes all gave \((6,10)\); 749 admitted an integral anchor and nine were infeasible.

As a direct tableau check, \((\lambda,\mu,\nu)=((4,4,4,4,3,2,1),(3,1),(4,4,4,4,4,3,2,1))\) gave **\(3,6,10\)**. Its stretched skew shape has four rows of length \(M\) in disjoint columns. The first row must contain only ones; the \(M\) twos can be distributed freely among the other three rows, giving exactly \(\binom{M+2}{2}\) tableaux.

The width-four scale-three hypothesis is exhausted. This favors the conjecture but does not settle higher scales or larger widths.
