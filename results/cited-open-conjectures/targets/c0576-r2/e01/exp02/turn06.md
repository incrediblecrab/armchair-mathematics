REPORT:

**No counterexample found.** In rank four, write \(Q=-\chi_M([L_D^{-1}])\) and \(V=\deg_M(D^3)\). The minimum attained with \(D\) nef and \(V>0\) was \(Q=0\). Asymmetric perturbations give an infinite family attaining equality, but none of the searches crossed below it.

| Heights and graphs searched | Exact result |
|---|---|
| Independent nonnegative leg and edge increments on the two seed graphs | Of 7,180,712 positive-volume tests, 9,821 had \(Q=0\); none had \(Q<0\). Both seeds reproduced: \((V,Q)=(5,0),(21,0)\). |
| Leg and edge increments on **all finite simple leg graphs**, \(1\le a\le15\) | No \(V>0,\ Q<0\) survived even the necessary empty-flag fractional-cover and whole-leg load bounds. No bound on the number of legs was imposed. |
| Independent pair and plane heights grouped by orbit, with the missing-edge endpoints distinguished, on \(K_n-e\) | No negative \(Q\) with \(V>0\), even in the flag relaxation, through \(a=9,7,6\) for \(n=4,5,6\), respectively. |
| Pair and plane heights with **no symmetry assumption**, on both seed graphs and \(K_5-e\) | Excluded counterexamples at \(a=3,4,5\) on all three graphs. At \(a=5\), none of the 9,964 projected negative search nodes survived the exact flag checks. |

**An asymmetric equality family.** On four legs omit edge \(34\). For any integer \(a\ge2\), set \(d_{13}=a-1,\ d_{12}=d_{24}=1\), with all other increments zero. The cubic gives
\[
Q=\binom{a-1}{3}-\binom{a-1}{3}=0,\qquad
V=a^3-(a-1)^3-2=3a(a-1)-1>0.
\]
For an exact nef certificate, assign nonnegative element masses \(w_e\) totaling \(a\); by (1.2) the coefficient at \(F\) is \(w(F)-z(F)\). For a flag ending at a plane \(H\), place \(z(H)\) in \(H\) outside the smaller flagged flats and the remainder outside \(H\). For a flag ending at a whole leg, leave that leg empty: the incident planes partition its complement after removing the leg, and their required masses sum to at most \(a\). For every other flag, place masses \(a-1\) and \(1\) on legs 1 and 2, respectively, outside the flagged flats. These assignments satisfy Definition 1.1, including for the empty flag.

The apparent \(Q=-1\) examples at \(a=5\) illustrate why the fractional flag check matters. In each, a singleton flag requires mass at least \(2\) on one block and at least \(3\) on each edge of a triangle disjoint from that block. Summing the triangle inequalities with weight \(1/2\) forces total mass at least \(2+9/2=13/2>5\), so the divisor is not nef. The evidence favors the inequality in this family; it does not settle the conjecture.
