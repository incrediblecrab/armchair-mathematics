REPORT:

**No counterexample among the 128 subdivisions tested.** In 127 cases, the fractional chromatic number equaled that of a shortest odd cycle. The one exception had \(\chi_f=16/7\), still \(1/21\) below the conjectured \(7/3\).

For each core and \(k\), I tested the first 32 inequivalent eligible assignments in nondecreasing total path length. I checked odd girth on every simple core cycle and verified both primal and dual terminal-LP certificates with exact integer arithmetic.

| Core | \(k\) | Total path length (count) | Exact \(\chi_f\) (count) |
|---|---:|---|---|
| Octahedron | 3 | 26 (3), 28 (8), 30 (21) | \(11/5\) (1), \(9/4\) (30), \(16/7\) (1) |
| Octahedron | 4 | 30 (5), 32 (16), 34 (11) | \(13/6\) (3), \(11/5\) (29) |
| Square antiprism | 3 | 30 (6), 32 (26) | \(9/4\) (32) |
| Square antiprism | 4 | 34 (10), 36 (22) | \(11/5\) (32) |

**The exceptional graph is reproducible.** Keep the unit square \(0,1,2,3\) in cyclic order. From those vertices to hub \(4\), use private paths of lengths \((2,3,5,3)\); to hub \(5\), use \((3,2,3,5)\). The resulting graph has 24 vertices and odd girth 9.

For an exact lower certificate, give weight 1 to the square and to the two length-7 paths \(0\to4\to2\) and \(1\to5\to3\), and weight 0 elsewhere. Then \(w(V)=16\) and \(\alpha_w=7\), verified by path dynamic programming. This also follows by hand: each path contributes at most three internal vertices, falling to two if both endpoints are selected. An independent set takes at most two square vertices, and if it takes two, they are the endpoints of one path. Taking one square vertex and three interiors on each path attains 7.

For the matching upper certificate, the terminal masks and their multiplicities are `4:1, 10:1, 17:1, 21:4, 24:1, 26:1, 34:1, 37:2, 42:4`, with bit \(i\) denoting vertex \(i\). These 16 colors give seven per terminal; I extended them along the private paths and verified disjointness on every expanded edge. Thus \(\chi_f=16/7\) exactly.

The retained square did produce an obstruction stronger than the shortest odd cycle, but its lower certificate is supported on a subdivision of \(K_4\). The short-assignment search therefore looks unpromising as a route to falsifying the conjecture; it does not rule out longer assignments or settle the conjecture.
