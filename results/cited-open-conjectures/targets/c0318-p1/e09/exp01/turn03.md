REPORT:
**No counterexample.** For both window sizes, the exact maximum is the fixed-ear star for every \(n\ge15\). The limiting maximum is exactly \(1/4\), not greater. This rules out the proposed window construction, not an unrestricted counterexample to Kalai’s conjecture.

| Window \(w\) | Nonempty traces | Ear-star traces by increasing chord count | Maximum limiting integer weight | Search nodes |
|---|---:|---|---:|---:|
| 8 | 428 | \(1,5,14,28,42,42\) | \(4096=4^6\) | 595 |
| 9 | 1,429 | \(1,6,20,48,90,132,132\) | \(16384=4^7\) | 3,769 |

**Finite-\(n\) certificate.** Put \(t=n-15\) and apply the specified factorial scaling to the completion counts. For each degree \(j\), the maximum coefficient of \(t^j\) over all trace cliques was exactly \([t^j]P_w(t)\), where
\[
P_8(t)=64(t+14)\!\!\prod_{a\in\{15,17,19,21,23\}}\!(2t+a),
\qquad P_9(t)=2(2t+13)P_8(t).
\]
The **same clique**—all traces containing \((0,2)\)—attains every coefficient maximum. Since \(t\ge0\), no clique can exceed its unscaled size \(C_{n-3}\). In particular, both maxima at \(n=15\) are exactly \(208{,}012\).

The search enumerated traces by triangulating the window with one exterior apex, discarding the empty trace. Two masks were adjacent exactly when their bitwise AND was nonzero. At each branch, cliques contained in a chosen chord star were bounded together; every other clique was covered by branching on its first selected trace outside that star. Pruning used integer upper bounds, including partitions into classes of mutually chord-disjoint traces, from each of which a clique can take at most one.
