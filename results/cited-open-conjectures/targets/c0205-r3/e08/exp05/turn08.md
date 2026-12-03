REPORT:

**No counterexample: the specified split-root construction is excluded.** Every strongly 3-connected 43-vertex glue in this family has a removable private heavy arc in each copy. This does not challenge the \(k=2\) theorem or settle the general \(k\ge3\) question.

Fix \(A=\{0,\ldots,4\}\) as the outdegree-3 class, \(B=\{5,\ldots,9\}\) as the indegree-3 class, and the matching as \(0\to5,\ 1\to6\). The search covered all **86,400** contact patterns, including all six relative port permutations. Relabeling and reversal reduced these to **1,929 orbits**. Deleting the two matching tails or the two matching heads ruled out **1,276** orbits (43,050 patterns). For all remaining **653** orbits (43,350 patterns), the direct cut encoding was **UNSAT**, with none unresolved. It allowed every private arc choice consistent with the degrees and matching, and required each present \(B\to A\) arc to be the sole crossing of some cut with \(|S|\le2\). No forest or fragment bound was needed.

The closure test is necessary for the glue: after any two vertex deletions, at least one of the other three copies has no private deletion. Its private subgraph is strongly connected because it is the core minus its root, or its reverse. It therefore supplies a path between any surviving terminals. A bypass in the temporary clique closure thus gives a bypass in the actual glue, **without retaining any clique arc**.

For the contact tails \((2,5,6)\) and heads \(\{0,1,7\}\), the failure was stronger: **all six private heavy arcs were removable** for every feasible core and every pairing. One reproducible closure has outgoing row masks, with bit \(v\) denoting head \(v\):
`[56,88,1048,22,13,2566,4357,771,736,480,6145,5122,3200]`.

Delete the clique arcs on \(10,11,12\). In copy \(j=0,1,2,3\), map terminal \(t\) to \(t-10\) and private vertex \(i\) to \(3+10j+i\); reverse copies 2 and 3. This graph passed **all 947 deletion checks**, had no \((3,3)\) vertex, but only **128 of 152 arcs** were critical. For example, \(8\to4\) has three internally disjoint bypasses: \(8\to1\to4\), \(8\to5\to6\to4\), and \(8\to12\to10\to4\). It is strong 3-connectivity, not minimality, that survives the gluing.
