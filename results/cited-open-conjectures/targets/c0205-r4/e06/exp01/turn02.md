REPORT:

**Maximum heavy-arc score: 0 of 19.** The degree filter retained 66 choices for each side, giving 4,356 labeled completions. Every completion passed all 154 vertex-deletion tests for strong 3-connectivity. In every completion, **all 19 heavy arcs were individually dispensable**; the other 42 arcs were critical by degree. Thus none of the completions was minimally strongly 3-connected.

The bridge test used the endpoints directly: for each surviving arc \(u\to v\) and deletion set \(S\), the arc is a strong bridge of \(D-S\) exactly when removing it leaves no path from \(u\) to \(v\). The complete deletion-and-bridge table had SHA-256 `d59fdc8c352988b11eab4b1fa5519a26eb37c2644c60f2552eb8a1b7fa628aa4`.

For a reproducible example, use offsets \(\{1,2,3\}\) on both sides and the prescribed hub arcs. Delete internal arcs with local index pairs \((0,1),(3,4),(6,2)\) in \(P\) and \((2,3),(5,6),(4,0)\) in \(Q\); insert \(q_5\to p_1\). That heavy arc has three internally vertex-disjoint bypasses:
\[
q_5\to q_0\to z_0\to p_1,\qquad
q_5\to q_1\to q_2\to z_1\to p_3\to p_6\to p_1,\qquad
q_5\to z_2\to p_5\to p_1.
\]
No two vertex deletions avoiding its endpoints can block all three. Ordinary strong-connectivity traversal independently confirmed the full bridge table for this example.

**The specified circulant family is ruled out.** Its failure is minimality, not connectivity. This does not settle the unrestricted \(k=3\) question.
