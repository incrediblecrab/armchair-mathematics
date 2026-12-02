REPORT:

The remaining \((k,n)=(4,15)\) profile is excluded. **The exact maximum is 3 critical heavy arcs out of 12** in a strongly 4-connected realization. Minimality requires all 12. Combined with the earlier profile reductions, this rules out order 15 for \(k=4\); it does not settle the general \(k\ge3\) question.

The search covered all **4,385** color-preserving heavy-forest types, without assuming the earlier component bound. Their orbit sizes sum to **171,071,057,920** labelled forests, matching an independent labelled-tree count. All four-matching endpoint choices and all seven choices of exceptional vertex were allowed. The matching bijection need not be enumerated: for a subset of one shore, its matching neighbors are distinct, so only the matched endpoints on that shore affect the boundary size.

For each forest, I joined the masks from the two interiors. On \(Y\), a subset marks an arc exactly when its out-boundary has size four and deleting the arc removes a vertex from that boundary; on \(X\), the test uses the in-boundary. The four-matching pure-side rule makes these tests exhaustive for heavy criticality. An independent four-mark test bounded 1,100 forest types by three directly; the other 3,285 had checked UNSAT refutations totaling 1,573,347 RUP additions. The replay is in turn 5, with manifest SHA-256 `c7775682c4bc395fd125c67a2b8ae1da5bd8568360f6954583691136222c66fc`.

**Attainer, not a counterexample.** On vertices \(0,\ldots,14\), with bit \(j\) denoting successor \(j\), the row masks are `[226,2145,4184,8276,39,27,43,7171,26116,22660,25348,20632,2480,1864,10048]`. The graph passed all **576** vertex-deletion sets of size at most three. Rechecking all 576 sets after each of its 68 single-arc deletions found exactly three critical heavy arcs, each with a unique separating triple:

| Deleted heavy arc | Separating vertices |
|---|---|
| \(12\to5\) | \(\{4,6,7\}\) |
| \(13\to3\) | \(\{2,6,9\}\) |
| \(14\to6\) | \(\{2,9,13\}\) |

All 56 nonheavy arcs were critical. The other nine heavy arcs were removable.
