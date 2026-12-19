REPORT:

No counterexample survived. For \(k=3\), \(m=14\), and \((r,s,p,\ell,h)=(7,7,0,4,11)\), the computation excludes all three remaining nonmatching low-low layouts, up to transpose. Together with the previously reported matching-layout exclusion, this rules out the tuple, not the higher-\(k\) conjecture.

| Low-low layout | Mixed witness projections passing the expansion bounds | Forest classes surviving |
|---|---:|---:|
| Three-edge path plus an independent edge | 0 | 0 |
| Two stars with centers on opposite sides | 1 | 0 |
| Row-centered star plus two independent edges | 8 | 0 |

The projections confirm the proposed restrictions. For opposite stars, the two centers are the only selected low vertices. Their high neighbors fix the five selected high vertices on each side, so a fixed matrix has at most one mixed rectangle. For the row-centered star, only its center is selected among low rows. Both independent-edge heads are selected among low columns; the eight projections correspond to subsets of the three unused low columns. Passing these bounds does not assert that a projection is realizable.

Of the **1,981** color-preserving heavy-forest classes, 369 failed the mixed-matching degree requirement, 815 more failed component capacity, and 789 more failed the initial leaf bound. The decisive test on the last eight was local: a \(t\)-vertex tree has exactly \(10-t\) unused nonneighbors, and a leaf whose witness side has size \(q\) consumes \(q-2\) of that budget. I tested \(q=4\) both by SAT with exact mixed margins and by direct enumeration of the four selected supports. Even the latter test, which leaves the other ten supports free, forced **at least one unit of excess in some component of every forest**, for every layout.

Thus the witness restriction works as an exclusion. No joint witness assignment or contraction survived to require the 106 vertex-deletion checks. The evidence is consistent with the higher-\(k\) analogue and does not challenge the \(k=2\) theorem.
