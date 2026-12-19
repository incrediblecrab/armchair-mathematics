REPORT:

**No counterexample: the specified order-21 action on the \(s=15\) pencil is excluded.** Exactly 700 triples of short orbits satisfied every required two-edge intersection, but none admitted a signing. Thus no choice of the four long seeds can complete a solution.

Write \(X,Y,Z\) for the short seeds with neighbor pairs \(\{v,A_0\},\{v,B_0\},\{A_0,B_0\}\), respectively. The counts are for labeled seeds, before quotienting by relabeling.

| Short orbits | Pass all two-edge intersections | Also pass rectangle XOR |
|---|---:|---:|
| \(X\) | 92 | 92 |
| \(Y\) | 92 | 92 |
| \(Z\) | 68 | 35 |
| \(X,Y\) | 1,290 | 1,130 |
| \(X,Z\) | 326 | 0 |
| \(Y,Z\) | 326 | 0 |
| \(X,Y,Z\) | 700 | 0 |

For each seed, I adjoined the forced 4-cycle to every degree-two union of four of the 22 edge orbits on the moving vertices. This gave exactly 397 completions per seed, with no cycle-type restriction. I developed all seven translates. After normalizing pencil signs, the pencil–factor equations require one incoming and one outgoing edge at every vertex, so each cycle has one independent orientation bit. I row-reduced the factor–factor rectangle equations over \(\mathbb F_2\), allowing independent bits even on different translates. Every one of the 326 intersection-compatible \(X,Z\) pairs reduced to \(0=1\); these two required orbits alone therefore rule out a lift.

This excludes the proposed symmetry, not other \(s=15\) supports or other orders. Payne’s conjecture remains unresolved.
