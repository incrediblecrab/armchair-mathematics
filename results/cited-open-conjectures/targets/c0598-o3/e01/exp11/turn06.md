REPORT:

**No counterexample was found. The four-clique residue lift cannot give \(g<p\) at \(k=6\), for any of its six residue tables or any sheet count.** The \(C_5/C_6\) lift also failed on all 129 position tables tested, but that search was not exhaustive.

For the four-clique lift, the exclusion comes from two exact certificates:

1. **Three-cop capture.** Leave clique \(R\) empty and start one cop in each other clique. After the robber chooses a vertex in \(R\), move the cop from \(F\) into \(R\). If the other two cops can reposition within their cliques to cover every robber exit into \(F\), capture follows on the next cop turn. Testing the residue translates gave 1,249 resistant triples out of 5,209,260 unordered triples of nonempty incident table types. **None was resistant on one sheet**, where equal-sheet and all-sheet edges coincide. A missing clique pair is also three-cop win: guard the complementary two cliques, and the robber cannot switch between the missing pair while the third cop approaches.
2. **Induced \(P_6\).** With all pairs nonempty, 356,705 normalized six-table tuples resisted the capture test at all four cliques. After fixing residue origins, these had \(7^3\) remaining phase choices each. **Every one of the 122,349,815 phase tuples already had an induced \(P_6\) on two sheets**, using just three cliques. The test required all five path edges and all ten nonedges. Retaining those vertices preserves the path at every larger sheet count.

Thus every resistant table has \(g\ge2\) and \(p\le2\); resistance itself was **not** counted as a robber win. Exact game fixed points on 3,760 sampled resistant instances all gave \(g=\infty\): 199 had \(p=1\), and 3,561 had \(p=2\). In the exhaustively tested cyclic-distance subfamily, all 177,066 connected tables had \(g=\infty\); the counts for \(p=1,2,3,4,\infty\) were respectively 61,626, 103,116, 7,315, 462, and 4,547.

For the **\(C_5/C_6\) lift**, every tested table had \(g=\infty\) at every fixed copy count. The exact first label count admitting an induced \(P_6\) was:

| \(p\), 1 copy | \(p\), 2 copies | \(p\), each of 3–6 copies | Tables |
|---:|---:|---:|---:|
| 2 | 2 | 2 | 84 |
| 3 | 2 | 2 | 9 |
| \(\infty\) | 2 | 2 | 29 |
| \(\infty\) | 3 | 2 | 2 |
| \(\infty\) | \(\infty\) | 2 | 4 |
| \(\infty\) | \(\infty\) | \(\infty\) | 1 |

Here \(\infty\) is not a timeout: a staged game transition uses at most five names per index, and a \(P_6\) uses at most six. Larger index sizes introduce no new equality patterns. The four-clique route is ruled out; the tested cycle lifts give no evidence against Sivaraman’s conjecture.
