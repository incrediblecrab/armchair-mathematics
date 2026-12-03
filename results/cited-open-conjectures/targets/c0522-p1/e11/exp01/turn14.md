REPORT:
No counterexample to Conjecture 1.1. The proposed local impossibility is **false**: at a minimum-codegree \(5+7\) root, every \(G\)-edge among the four ordinary rows can have a witness simultaneously, even with full complementary-half closure. Nevertheless, the computation excludes this root from a **minimally** 6-extendable counterexample: a different edge must be dispensable.

**Explicit local counterexample.** Label the vertices \(0,\ldots,23\). Put \(W=\{0,\ldots,4\}\), \(x=5\), \(B=\{6,\ldots,12\}\), \(y=6\), \(T=\{13,14,15\}\), and \(R=\{16,\ldots,23\}\). Construct \(G\) by taking its complement \(H\) to have exactly these edges:
\[
W\times B,\quad \{x\}\times(B-\{y\}),\quad T\times(\{x\}\cup R),\quad
\{(0,1),(1,2),(0,4),(2,4)\}.
\]
The ordinary rows are \(0,1,2,3\). The root edge \(xy\) has minimum \(H\)-codegree zero, and \(\delta(G)=14\).

Counting perfect matchings on all \(2{,}704{,}156\) labeled halves found exactly two nonmatching halves: \(W\cup B\) and its complement. Thus \(G\) is 6-extendable. For each ordinary edge \(uv\), the table gives a witness half \(S\) as a hexadecimal mask, with bit \(i\) denoting vertex \(i\).

| \(uv\) | \(S\) | \(p(S)\) | \(p(S-\{u,v\})\) | \(p(V-S)\) |
|---|---:|---:|---:|---:|
| \(0,2\) | `0x31fd5` | 210 | 210 | 630 |
| \(0,3\) | `0x11fdb` | 105 | 105 | 315 |
| \(1,3\) | `0x11fcf` | 105 | 105 | 315 |
| \(2,3\) | `0x11fde` | 105 | 105 | 315 |

The complete edge check distinguishes this graph from a conjecture counterexample. Edges \((0,2),(1,4)\) each have 168 eligible forcing halves. The four edges from vertex 3 to \(W-\{3\}\) and the three edges within \(T\) each have 12. Edge \(xy\) has five. The other **194 edges have none**.

**Why the branch still closes.** The rooted seven-vertex census and two-walk bound left \(101,415,422,106,6,0\) possible rooted \(H[B]\) types at minimum codegrees \(0,\ldots,5\), respectively. Every surviving type had \(D=B\). When the ordinary rows induce a \(G\)-clique, the joint slack and Tutte tests excluded every multiplicity pattern: for distinct slack classes, all 24 remaining eligible halves across five templates were ruled out by the 13-vertex cut obstruction.

When the ordinary rows do not induce a clique, the only surviving \(H\)-profiles were \(C_4\), \(P_4\), and \(P_3\sqcup K_1\). Rechoosing which four \(B\)-blind vertices are ordinary either gives an already excluded profile or exposes a saturated \(C_4\) or \(C_5\). For a cycle vertex \(u\), the edge \(ux\) cannot be forced: against one fixed matching of \(B-y\), 5,451 of the 5,460 alternating-path endpoint pairings admit a single flip avoiding \(ux\); the remaining nine admit a double flip.

Thus the useful exclusion is **not** that some ordinary internal edge lacks a witness. It is that witnessing all of them leaves another edge unforced. This settles the tested minimum-codegree \(5+7\) branch, not the conjecture as a whole.
