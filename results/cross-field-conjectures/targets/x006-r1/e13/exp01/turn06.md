REPORT:

**No counterexample exists in the two-exception family tested.** Let \(\mathcal A=\{(sx,sy,s,s):s=\pm1,\ x,y\in\{0,1,2,5\}\}\). For every \(W,V,Z\in\mathcal A^*\) and every choice of common signs for the exceptional columns \(c,e\), the word \(WcVeZ\) admits **one recipient map that works for all eight nonnegative exceptional magnitudes simultaneously**. There is no bound on the lengths of \(W,V,Z\).

All four labeled frontier searches closed. The last three columns distinguish the checks at the second insertion from those on subsequent ordinary arrivals.

| Signs \((c,e)\) | References after both | Witnesses at second insertion | Ordinary edges after both | Witnesses on those edges |
|---|---:|---:|---:|---:|
| \(+,-\) | 9,039 | 9,438 | 289,248 | 7,078,544 |
| \(-,+\) | 9,039 | 158,124 | 289,248 | 7,108,051 |
| \(+,+\) | 8,001 | 9,466 | 256,032 | 5,593,321 |
| \(-,-\) | 3,294 | 61,228 | 105,408 | 1,442,130 |

The check used the worst corrected row deficit \(p(k)=d-(4-B)\max(r,k)\), rejecting \(B>4\) and accepting equality at \(p(0)=0\). Before the second exception, dominance was checked at \(k=0,1,2,5\) **and on the tail slope** \(B-4\). These comparisons cover every real \(k\ge0\), since there are no other breakpoints. This matters because inserting an eligible exception of coefficient \(b\) takes the supremum of \(bq+p(\max(k,q))\) over all \(q\ge0\); checking only ordinary repair sizes would not justify that transition.

Starting from the empty allocation, a separate integer check reconstructed fair labeled successors and verified, for **every** target state on every retained edge, a source state and recipient yielding a successor no worse than the target. Thus a map can be traced through the entire word, not just found separately at each prefix. No uniform frontier emptied, so there was no candidate requiring fixed-magnitude synthesis or a disjoint-mask infeasibility test.

**The two-exception direction is exhausted for this alphabet.** The common-sign reduction in the research log extends the existence result to exceptional columns with row-dependent signs. A four-agent counterexample relative to \(\mathcal A\) therefore needs at least **three** exceptional columns. Unrestricted existence and polynomial-time computability remain unresolved.
