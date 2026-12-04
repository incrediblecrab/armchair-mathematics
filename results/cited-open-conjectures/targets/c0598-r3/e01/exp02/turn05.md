REPORT:

**No counterexample exists in the rotationally coupled Petersen-frame family.** All 4,095 nonempty masks satisfy the conjecture at every finite width \(n\ge2\) and every \(k\ge5\). This rules out the hypothesis, not counterexamples outside the family.

At \(k=6\), the exact results were:

| Width | \(P_6\)-free masks | Three cops win in one turn | Three cops need two turns |
|---|---:|---:|---:|
| 2 | 270 | 257 | 13 |
| 3 | 204 | 199 | 5 |
| Every \(n\ge4\) | 195 | 173 | 22 |

The path search extended only chordless prefixes. The game computation allowed passes and worked backward from capture, requiring a winning continuation for **every** robber reply. Widths 2 through 6 suffice: a six-vertex path uses at most six frame labels, and moving one token at a time in the three-cop game uses at most five labels across a transition. The Petersen-adjacency control is tight at every width: it is \(P_6\)-free, two cops lose, and three win in two turns starting at \(a_0,a_2,b_1\) in one frame.

For \(k\ge7\), stationary cops in one frame were used to block all interframe edges available to an uncaptured robber. Additional cops could then walk to a set dominating the remaining vertices in the robber’s frame. At width 2 this certified \(c(G)\le4\) for 4,051 masks. For each of the other 44, the search found an induced \(P_{b+2}\), where \(b\) was the certified cop upper bound. At every width \(n\ge3\), 3,965 masks had \(b\le4\); the other 130 had an induced \(P_{b+2}\), witnessed at width 2 for 127 masks and at width 3 for the last three. Such a path rules out \(P_k\)-freeness for \(k\le b+2\), while \(k\ge b+3\) gives \(c(G)\le b\le k-3\).

Finally, \(k=5\) cannot yield a counterexample here: \(a_0,a_1,a_2,a_3,a_4\) induce a \(P_5\) inside every frame.
