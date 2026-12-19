REPORT:

**No counterexample exists in the specified six-cell family.** At \((\nu,k)=(28,7)\), the irregularity and \(\delta\ge16\) filters left 10,241 templates, representing 3,168 nonisomorphic graphs. Exactly 1,120 were 7-extendable. Every one had at least **238 individually removable edges**.

| Status of the \(7+7\) half and its \(1+3+5+5\) complement | Graphs | 7-extendable |
|---|---:|---:|
| Neither has a perfect matching | 50 | 10 |
| Exactly one has a perfect matching | 597 | 0 |
| Both have a perfect matching | 2,521 | 1,110 |

In each of the ten extendable graphs with bad halves, the displayed pair was the **only** bad pair, and both halves were disconnected. In the other 1,110 extendable graphs, every half was matchable. Thus the proposed connected bad half with a nonempty Tutte barrier never occurred.

The exact test counted perfect matchings \(P(S)\) on all 2,716 symmetry signatures of 14-sets using the fixed-vertex matching recurrence. Extendability required \(P(S)>0\iff P(S^c)>0\) for every signature, with at least one matchable half. An edge \(xy\) was counted as indispensable only when some half containing it satisfied \(P(S)=P(S-\{x,y\})>0\) and \(P(S^c)>0\).

**Closest graph:** Take two disjoint \(K_7\)'s on one side. On the other, take a \(K_3\) disjoint from five triangles sharing a single common vertex and otherwise vertex-disjoint. Add every edge between the two sides. This graph has \(\delta=16\) and 256 edges. Exactly 18 are indispensable: the three \(K_3\) edges and all 15 edges of the five triangles. For any edge inside either \(K_7\), the exact minimum number of perfect matchings surviving its deletion on a previously matchable half containing it was **6**.

This exhausts the hypothesis, not the conjecture.
