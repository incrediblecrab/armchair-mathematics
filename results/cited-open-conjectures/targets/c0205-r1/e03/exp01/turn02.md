REPORT:

**The proposed gluing is ruled out.** Across all 48 specified hosts, exactly 6,640 host-labelled spanning subdigraphs had minimum indegree and outdegree at least 3 and no \((3,3)\) vertex. All 6,640 were strongly 3-connected, but each had **at least 16 removable arcs**. Four attained 16. Thus none is a counterexample to the \(k=3\) analogue; the general question remains unresolved.

The search was exhaustive: if deleting an arc from the full host already violated the degree conditions, every admissible subdigraph had to retain it. This left 6–10 optional arcs per host and 19,584 subsets to test. For each degree-admissible subset, I counted an arc as essential exactly when it was the **sole** arc crossing some directed cut after two vertex deletions. This also detects failures after fewer deletions: any failed cut can be padded to two deletions while preserving one vertex on each side. The per-host minimum was 16–17 when both copies used \(z=0\) without reversal, 22 when both used \(z=2\), and 18 in every other case.

An example attaining 16 uses the identity gluing on \(\{7,8,0\}\), without reversal. Its outgoing masks, in vertex order \(0,\ldots,14\), are:
```text
[2570, 201, 56, 387, 97, 22, 52, 21588, 25700, 18689, 14336, 897, 24577, 5632, 13312]
```
It passed forward and reverse reachability for all **121** deletion sets. Of its 56 arcs, 40 were essential. The arc \(1\to0\) illustrates why the degree condition cannot be used to certify minimality: deleting it makes vertex 1 a \((3,3)\) vertex, **but preserves strong 3-connectivity**. Its three internally disjoint bypasses are \(1\to3\to0\), \(1\to6\to4\to0\), and \(1\to7\to12\to0\).
