REPORT:
**No counterexample was found.** Across all perfect matchings of the 32 sampled edge-minimal bipartite graphs at each parameter pair, the fewest \((k,k)\) vertices in a contraction was **6** for \((3,10)\) and **8** for \((4,12)\). Neither came as close as the supplied control, whose exact optimum was **4** in both cases.

| \((k,n)\) | Exact minimum cost: number of graphs | First best seed | Vertex-deletion checks per optimal contraction | Arcs individually certified critical |
|---|---|---:|---:|---:|
| \((3,10)\) | 6: 2, 7: 5, 8: 13, 10: 12 | 26 | 56 | 990 total |
| \((4,12)\) | 8: 5, 9: 9, 10: 16, 12: 2 | 5 | 299 | 1,583 total |

The obstruction was the **number of degree-\((k+1)\) endpoints**, not a poor choice of matching. If there are \(L\) such endpoints across both parts, every perfect matching must pair two of them on at least \(L-n\) edges. The exact matching optimum attained that lower bound on **all 64 graphs**. Changing the matching made no difference on 62 graphs; on the other two, the best and worst costs differed by one.

The runs used Python `Random(seed).shuffle` on row-major edge indices, with seeds 0–31. For each optimal contraction, every deletion of at most \(k-1\) vertices preserved strong connectivity. For every arc \(u\to v\), the computation found a set of at most \(k-1\) other vertices whose deletion made \(v\) unreachable from \(u\) after removing that arc. Thus all 64 optimal contractions were minimally strongly \(k\)-connected by the paper’s definitions. **Choosing a different matching is ruled out for these graphs.** The sampled construction looks unpromising, but it does not settle the \(k\ge3\) analogue.
