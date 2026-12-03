REPORT:
**No counterexample.** The exact search excluded every Horn-strict rank-eight boundary whose hive polytope has dimension three: none has exactly three integer hives. The search imposed no bound on partition parts.

I encoded each side by the seven gaps between consecutive parts. Up to permutation of the three tensor weights and simultaneous reversal, there are **179,736** gap-pattern classes. Exact rank and support checks left **6,616** candidates for a Horn-strict three-dimensional fiber. All had \(\sum_B\binom{|B|}{2}=18\), summed over constant-part blocks on the three sides; this was checked rather than assumed.

For **6,375** candidates, the tight-rhombus equations excluded every fractional vertex in at least one LR-equivalent hive orientation, given an integer anchor. A bounded three-dimensional polytope has at least four vertices, so these classes cannot have coefficient three.

For the remaining **241** classes, the saturated displacement lattices gave 22 signed moves in 172 classes and 28 in 69. Up to translation, this produced **51,762** connected triples. Of these, **47,355** already forced a fourth hive from the minimum slacks needed by the triple. After imposing full dimension, the remaining possibilities occupied **7,762** slack boxes. Exact anchor feasibility rejected all of them: 80 classes were infeasible even over the reals, and the other 161 had no integer solution. A separate SAT check rejected all 241 using only the slack thresholds \(s\ge1\) and \(s\ge2\) and necessary constraints; it did **not** assume \(s\le2\).

The proposed rank-eight, dimension-three route is exhausted. This supports the conjecture but does not settle other hive dimensions or higher ranks.
