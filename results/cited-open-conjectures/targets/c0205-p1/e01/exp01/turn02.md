REPORT:

**No counterexample exists for \(k=3\) on at most eight vertices.** At \(n=8\), the exact maximum was **one critical tree arc out of seven**. Minimality requires all seven. This rules out the proposed construction without settling the analogue at larger orders.

With the \(A\to B\) matching fixed, I exhausted all 4,096 labeled spanning trees and all \(3^6\) internal choices per tree. Of 2,985,984 configurations, 12,544 had the required degrees, and 12,543 remained strongly connected after all 37 vertex deletions of size at most two. Among those, **12,228 had zero critical tree arcs, 315 had one, and none had two or more**. For each tree arc \(u\to v\), the test removed that arc alone and checked whether any allowed vertex deletion left \(v\) unreachable from \(u\).

One graph attaining the maximum has out-neighborhoods, in vertex order \(0,\ldots,7\),
\[
(124,\ 235,\ 016,\ 012,\ 0127,\ 0367,\ 3457,\ 3456),
\]
where each digit denotes a neighbor. Its sole critical tree arc is \(5\to0\): after removing it and deleting \(\{3,4\}\), the set reachable from \(5\) is exactly \(\{5,6,7\}\). In contrast, removing \(4\to0\) leaves three internally disjoint paths from \(4\) to \(0\), via \(2\), via \(1,3\), and via \(7,5\).

The exhaustion covers all eight-vertex counterexamples: Mader’s two lower bounds force the outdegree-three and indegree-three sets to have four vertices each if they are disjoint, excluding \(n<8\). At \(n=8\), two vertices cannot cover the \(A\to B\) arcs, so \(q\ge3\). Degree counting gives \(h\ge q+4\), while the heavy-arc forest gives \(h\le7\). Thus \(q=3\) and \(h=7\): the three forward arcs must be a matching, the seven reverse arcs a spanning tree, and every higher semidegree is exactly four.
