REPORT:

**The three-copy rewiring hypothesis is excluded for both profiles.** No simple completion with the prescribed degrees and retained bidirected edges is minimally strongly 3-connected, even if same-copy arcs are allowed and the routing requirement is dropped. This rules out the proposed family, not the general \(k=3\) analogue; it does not challenge the \(k=2\) theorem.

| \((q,h)\) | Labeled degree-compatible cross-only outputs | Heavy-forest orbits after the leaf-slack bound | After the leaf-neighbor test | With simultaneous witnesses |
|---|---:|---:|---:|---:|
| \((3,12)\) | 553,632,852,059,023,932 | 8,442 | 906 | 0 |
| \((4,13)\) | 1,155,963,897,983,560,680 | 41 | 0 | 0 |

The exclusion used necessary conditions for minimality, not a sample of those output graphs. Each heavy arc \(xy\) needs a partition \((U,S,W)\) with \(|S|=2\) and \(xy\) the **only** arc from \(U\) to \(W\). The heavy arcs must form a forest, and witnesses for arcs sharing a head must have disjoint tail shores, dually for a shared tail. The leaf tests bound the shore sizes using these disjointness and degree constraints.

For \((3,12)\), the search considered all **857,220** ordered partitions with \(|S|=2\) and both shores of size at least two, as required for a heavy arc. Of the 906 remaining forest orbits, **804** had a heavy arc with no admissible witness. Of the last 102, **95** could not use a single placement of the retained bidirected edges compatible with every arc’s witness. In the other **7**, the shores at a common endpoint could not be disjoint while all avoiding that endpoint’s required light neighbors. Thus individual witnesses never coexisted in one completion.

As a separate check directly from the definitions, 405 distinct outputs had verified tagged routes. In each of the four profile/routing combinations, 32 outputs with acyclic heavy arcs passed **all 121 vertex-deletion checks**. Across those 128 strongly 3-connected examples, **not one heavy arc was critical**. Routing and connectivity were attainable; minimality was the obstruction.
