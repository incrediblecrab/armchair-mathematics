REPORT:

**All 27,770,358,330 labeled regular completions of the proposed core contain a 2-balanced directed 10-cycle.** The core has zero simply balanced 4-cycles, so the four-class obstruction is genuine, but it does not extend to \((c,r,k)=(5,4,2)\).

The enumeration found **1,541,760** unordered pairs of disjoint directed core paths using exactly two vertices per old class. Grouped by the smaller path’s vertex count \(1,2,3,4\), the counts were \(467{,}712,\ 449{,}280,\ 419{,}328,\ 205{,}440\). These reduced to **22,560** distinct endpoint signatures and **270,720** cycle-forbidding clauses. The attachment constraints (row sums 2, column sums 8) were satisfiable alone and **UNSAT** with those clauses.

The test is exact: deleting the two fifth-class vertices from any 2-balanced cycle leaves two nonempty paths because there is no edge within the fifth class. Conversely, each forbidden closure joins an enumerated path pair into a simple 2-balanced cycle. This rules out the entire proposed family, not counterexamples to Conjecture 1.2 elsewhere.
