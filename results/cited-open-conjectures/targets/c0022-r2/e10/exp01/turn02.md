REPORT:

**No counterexample: none of the 6,141 index-two subcode tests produced a distance-regular graph.** Every quotient first failed at layer 3 or 4, so none qualified for the cosine-score comparison in (2). This exhausts the proposed family but does not settle the endpoint conjecture.

For each parent, I tested all 2,047 nonzero masks \(f\), taking \(H=\{\sum_j t_jr_j:\operatorname{popcount}(f\mathbin{\&}t)\text{ is even}\}\) in the supplied basis. BFS from the zero coset gave the exact distance of every vertex. I counted its coordinate-flip neighbors in the preceding, same, and following layers. Translation invariance makes this one-root test sufficient.

Each row gives the number of masks with that diameter and first failing layer, plus one explicit witness. The hexadecimal words \(x,y\) represent cosets in the indicated layer of the sample quotient.

| Parent | Diameter | First failing layer | Masks | Sample \(f\) | \(x:(c,a,b)\) | \(y:(c,a,b)\) |
|---|---:|---:|---:|---|---|---|
| G23 | 8 | 4 | 2,047 | `0x1` | `0xf`: (4,0,19) | `0x1e`: (16,0,7) |
| P22 | 7 | 3 | 2,046 | `0x1` | `0x7`: (3,0,19) | `0xe`: (3,12,7) |
| P22 | 7 | 4 | 1 | `0x400` | `0xf`: (16,0,6) | `0x17`: (20,0,2) |
| R22 | 7 | 3 | 2,024 | `0x2` | `0x7`: (3,0,19) | `0xd`: (6,0,16) |
| R22 | 7 | 4 | 1 | `0x400` | `0xf`: (16,0,6) | `0x17`: (20,0,2) |
| R22 | 8 | 3 | 22 | `0x1` | `0x7`: (3,0,19) | `0xe`: (6,0,16) |

The unique mask reaching layer 4 before failure for P22 and R22 is the **same subcode** in both: `0x400` deletes the eleventh basis row, leaving the span of `0x149f << j` for \(0\le j<10\). Its two layer-4 cosets have 16 and 20 inward neighbors, ruling it out directly.
