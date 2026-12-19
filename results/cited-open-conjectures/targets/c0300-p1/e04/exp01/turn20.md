REPORT:

**No counterexample was found.** Joining two pieces by three matching edges can increase the fractional chromatic number, but no tested join exceeded \(8/3\). The hypothesis is ruled out at every order when **both** pieces have an adjacent pair of terminals. The general conjecture remains unresolved.

A rebuildable example shows the increase is real: delete one vertex from each of two dodecahedral graphs and match their three exposed neighbors in any order. Each piece has \(\chi_f=5/2\); the join has **\(\chi_f=38/15\)**. With unit weights, the maximum independent-set sizes for terminal masks \(0,\ldots,7\) are \((7,7,7,8,7,8,8,7)\) on each side. Every size-eight mask uses two terminals, so two such masks cannot be disjoint. Thus \(A=15\), \(W=38\), and \(3W-8A=-6\). The rational coupling LP attains the matching upper bound \(38/15\).

| Search | Exact result |
|---|---|
| 18 edited planar pieces, all pairs and matching orders | All 1,026 joins had \(\chi_f\le13/5\); only the six dodecahedral self-matchings increased it over both pieces. |
| 26 pieces retaining a tight induced core | All 2,106 joins had \(\chi_f=8/3\). |
| 1,094 cofacial terminal-triple types on 254 pieces | All 3,593,790 joins admitted \(3/8\) marginals, including 3,545,796 with more than 20 degree-three vertices. |
| 902 pieces obtained by deleting a vertex from cubic polyhedra through order 18 | All 2,443,518 fully cubic joins admitted \(3/8\) marginals. |

Counts include matching orders and are not counts of nonisomorphic graphs. The direct LP results used rational certificates; the larger counts used exact local distributions and a common coupling certificate.

**Why adjacent pairs on both sides cannot work:** measure mask probabilities in eighths, with each terminal marginal exactly three. Recoloring an adjacent terminal pair lets each piece avoid the triple mask and keep each doubleton mass at most \(3/2\). These laws lie in a permutation-invariant region defined by zero triple mass, individual doubleton masses at most two, and total doubleton mass at most four. The region has 15 vertices. Checking all 256 Hall cuts exactly gave minimum slack zero: **any two laws in the region can be coupled on disjoint masks**, in every matching order.

The clearest remaining case is a pentagon with three consecutive terminals joined to three independent terminals \(b,a,c\), with \(a\) facing the middle one. Smaller planar completions exclude independent-terminal cuts on both sides in a **vertex-minimal** counterexample and reduce mixed cuts to this pentagon case; those reductions do not follow from individual colorability alone. The pentagon extends a right-side law exactly when, in eighths,
\[
h_{ab}\le2,\qquad h_{ac}\le2,\qquad h_{abc}\le1,
\]
where subscripts denote inclusive overlaps. Across all **4,875** marked cases obtained by deleting a vertex from an order-20 triangle-free cubic polyhedron, every right piece attained the stronger bounds **\(h_{ab}\le1,\ h_{ac}\le1,\ h_{abc}=0\)**. A counterexample here would need a piece for which **every** admissible fractional law violates at least one of the three extension inequalities. No tested piece came close.
