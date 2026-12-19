REPORT:

**Neither octahedral host admits a counterexample.** Among all strongly 3-connected spanning subdigraphs with no \((3,3)\) vertex, the exact minimum number of individually dispensable heavy arcs is **12 on the three-cap host** and **14 on the four-cap host**. Minimality requires zero.

| Caps | Order | Exact minimum | Heavy arcs in an attaining graph | Vertex-deletion sets checked on that graph | RUP additions checked to exclude a smaller score |
|---:|---:|---:|---:|---:|---:|
| 3 | 15 | 12 | 13 | 121 | 33,535 |
| 4 | 18 | 14 | 15 | 172 | 25,676 |

For the lower bounds, 155 labeled cap patterns passed the degree test and 107 also had a crossing perfect matching in each direction. Using all 107 patterns, I enumerated all **859,950** and **10,026,702** ordered cuts \((X,S,Y)\) with \(|S|=2\) and nonempty sides on the respective hosts. A heavy arc has a criticality witness exactly when it is the sole selected arc from \(X\) to \(Y\) on such a cut. The score bounds **at most 11** and **at most 13** were both UNSAT, with proofs independently checked to the empty clause.

The attaining graphs are reconstructible from these out-neighbor masks: bit \(v\) of entry \(u\) denotes \(u\to v\). Label \(+x,-x,+y,-y,+z,-z\) by \(0,\ldots,5\); number the caps in the stated face order, with fresh vertices in \(x,y,z\) axis order.

```text
3 caps: [1408,24600,4416,2067,198,12804,388,336,193,3112,2593,1545,24580,20512,12294]
4 caps: [1408,90128,16704,133633,32960,5636,388,336,193,3104,2561,1545,24612,20514,12292,196632,163858,98314]
```

In each graph exactly **one** heavy arc was critical: \(5\to13\) with unique witnessing deletion \(\{1,12\}\) for three caps, and \(5\to9\) with \(\{3,10\}\) for four. The fourth cap can leave a specified cap with **zero** dispensable arcs, yet it raises the *whole-host* minimum from 12 to 14. This rules out the proposed construction, not planar digraphs generally or the higher-\(k\) possibility.
