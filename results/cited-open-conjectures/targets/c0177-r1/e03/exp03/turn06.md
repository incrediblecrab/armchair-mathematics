REPORT:

**No counterexample among all 1,197 fullerenes of orders 40 through 52.** With `buckygen` unavailable, an offline dual-triangulation generator produced 40, 45, 89, 116, 199, 271 and 437 nonisomorphic graphs at the successive even orders, matching the census at each order. Every graph had a \((1,1,2,3)\)-packing colouring verified against distances in the original graph.

Every graph admitted a 2-packing \(C\) hitting all twelve pentagons with \(D=\varnothing\). Imposing face parity changed the exact minimum \(|D|\) to **one on 10 graphs and two on 2 graphs**; it remained zero on 1,185. The two largest gaps occurred at orders 40 and 50, both with pentagon clusters of sizes \((6,6)\) and minimum dual pairing sum 6. All four graphs attaining the largest pairing sum, 9, needed no \(D\). Thus the parity obstruction is real, but a large pairing sum did not identify the hardest cases.

**Rebuildable odd-cluster example.** Start with the cycle on \(\mathbb Z_{42}\) and join each \(i\) to \(i+a_{i\bmod 21}\pmod{42}\), using the zero-indexed offsets
```text
(-19,-10,19,-14,15,-17,11,21,8,17,14,4,10,7,4,-4,-8,-11,-4,-15,-7)
```
Its pentagon clusters have sizes \((1,1,5,5)\). The 2-packing \(C=\{3,6,14,22,26,34,37\}\) hits every pentagon. An independent enumeration found **9,506 maximal 2-packings; 442 hit every pentagon, but none left a bipartite complement**. Maximal sets suffice because deleting more vertices preserves bipartiteness. Exactly one \(D\)-vertex is necessary and sufficient, as witnessed in cycle order by `BABABAB2ABAB2ABABA2ABABAB2ABAB2BAB23BA2ABA`, where `A,B` are the independent colours and `3` denotes \(D\). The sole \(D\) can lie at any of the 30 vertices on the two five-pentagon clusters, but nowhere else.

Separated odd clusters can therefore **force use of the fourth colour**, not merely a different pentagon-hitting set. They do not prevent a four-colour solution anywhere in these orders, and the general question is not settled by this search.
