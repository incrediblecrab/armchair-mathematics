REPORT:
**No counterexample.** At rank six, off proper Horn equalities, no hive fiber of dimension 6–10 has Littlewood–Richardson coefficient three. The exclusion has no partition-size cutoff.

| Fiber dimension | Dominance-mask orbits | Exact infeasibility results |
|---:|---:|---:|
| 6 | 77 | 77 UNSAT |
| 7 | 38 | 38 UNSAT |
| 8 | 13 | 13 UNSAT |
| 9 | 3 | 3 UNSAT |
| 10 | 1 | 1 UNSAT |

**Coverage.** I checked all 3,100 triples of five-bit boundary-gap masks modulo side permutations and simultaneous reversal. A zero gap forces both rhombus slacks summing to it to vanish. Propagating these zeros through identities between pairs of slack sums gave at least five independent equalities on the ten internal coordinates for 2,968 masks, so their fibers have dimension at most five. For each of the remaining 132 masks, an integer-verified hive attained the nullity shown in the table: every slack nonconstant on the direction space was strictly positive. This dimension holds throughout the relative interior of the boundary face: subtracting a sufficiently small positive multiple of the witness boundary leaves a feasible boundary, whose hive can be added back to the scaled witness.

**Exact exclusion test.** Let \(E\) be an integral basis over \(\mathbb R\) for the fixed-boundary direction space, obtained by clearing denominators in a rational nullspace basis. Choose the lexicographically least integral hive in its \(E\)-coordinates. If the fiber has at most three integral hives, every lex-negative integral move must fail, and at most two distinct lex-positive moves can succeed. For slack vector \(s\) and slack change \(Bv\) under move \(Ev\), failure means exactly that \(s_j\le -(Bv)_j-1\) for some row \(j\). The subtraction of one uses integrality. Full fiber dimension also requires a single direction \(u\) with \((Bu)_j\ge1\) at every nonconstant row where \(s_j=0\).

I tested these necessary conditions using signed ternary moves, keeping the 450 lowest-cost moves per sign including ties, where cost is \(\sum_j\max(0,-(Bv)_j)\). I also tested doubles and triples of the 100 lowest-cost positive moves including ties. Even after relaxing the hive entries to reals, exact rational feasibility returned **UNSAT on all 132 masks**, including the last unresolved mask \((27,31,31)\).

Thus the proposed high-dimensional rank-six search is exhausted: **the premise already fails**, so no stretch test is needed there. Together with the previously reported lower-dimensional results and Horn factorization, this supports the conjecture through rank six, not in arbitrary rank.
