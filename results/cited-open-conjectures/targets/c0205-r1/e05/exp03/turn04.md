REPORT:

**No counterexample exists in this routed-seed family.** Among strongly 3-connected completions, the exact maximum is **three critical repair arcs out of four**. Every completion therefore has a removable arc and fails minimality.

In eight batches of 1,024 distinct routings, 8,030 routed graphs were already strongly 3-connected. The other 162 admitted 155,400 duplicate-free repair patterns. Every pattern contained an arc whose endpoints already had three internally vertex-disjoint bypasses before repair.

The exhaustive check ruled out what sampling might have missed. Up to relabeling the six new vertices, there are six repair patterns: two orientations when vertices 7 and 8 are paired, and four orientation choices when they have separate partners. For each pattern, the computation encoded every legal routing and required each repair to be the **sole arc crossing** some directed cut after two vertex deletions. The cut enumeration retained 10,074 possible witness partitions. Requiring both restored connectivity and four critical repairs was UNSAT in all six cases; the six proofs were independently checked by unit propagation, totaling 32,245 checked additions. Three critical repairs were attained in every pattern.

One completion attaining three has outgoing masks, in vertex order 0–14 with bit \(v\) denoting head \(v\):
`[2186,13321,12320,15360,16480,16900,16912,3076,676,1136,336,4544,274,16521,7]`.
It has no \((3,3)\) vertex and passes all 121 deletion tests. The same separator \(\{2,14\}\) witnesses criticality of each of \(8\to7,\ 9\to10,\ 11\to12\) after that arc is removed. The fourth repair, \(13\to14\), has three internally disjoint bypasses: \(13\to0\to11\to6\to14\), \(13\to3\to10\to4\to14\), and \(13\to7\to2\to5\to14\). In total, 14 of its 53 arcs are removable.

This excludes the specified construction, not the general \(k=3\) counterexample. It does not challenge the quoted \(k=2\) theorem.
