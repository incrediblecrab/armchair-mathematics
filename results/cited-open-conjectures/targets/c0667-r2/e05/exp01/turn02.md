REPORT:
**The hypothesis holds.** Every noncomet on 22 vertices has gap strictly greater than that of \(C(5,12)\). Comparing all eleven legal comet parameters also shows that \(C(5,12)\) is the unique minimizer up to isomorphism. This settles order 22, not the conjecture at every order.

Let \(D=2^{48}\). Exact Schur-inertia counts give the following strict bounds:

| Tree | Lower bound for \(Dg\) | Upper bound for \(Dg\) |
|---|---:|---:|
| \(C(5,12)\), minimum | 193275465346 | 193275465350 |
| \(C(4,14)\), runner-up | 228813817854 | 228813817858 |
| Closest noncomet | 484775783360 | 484775783364 |

The enumeration covered **3,926,353** unique-centroid classes and **1,697,403** centroid-edge classes. Removing the ten distinct comet classes left **5,623,746 noncomets**. For 5,623,743 of them, exact inertia gave exactly one eigenvalue above each of \(a/8192\) and \((a+16)/8192\) for an odd integer \(a\), proving \(g>1/512\). For the remaining three, the strict \(Dg\) intervals were \((484775783360,484775783364)\), \((525053691728,525053691732)\), and \((584790697036,584790697040)\). All three lower endpoints exceed the comet’s certified upper endpoint.

To rebuild the closest noncomet, start with a path on 12 vertices. At **each** endpoint attach three leaves and one pendant path of two edges. Even this tree has gap **more than \(5/2\) times** that of \(C(5,12)\).
