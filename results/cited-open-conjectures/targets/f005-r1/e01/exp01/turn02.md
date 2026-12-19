REPORT:

**No.** The degree-three bridge-chain hypothesis is confirmed. Already at \(t=1\), the seed is a pure normal 3-dimensional complex with \(\mathrm{fd}=1\) and diameter \(7>10-4=6\). This refutes the proposed Hirsch bound, not the paper’s separate upper bound \(2(n-4)\).

The following are **all facets** of the seed on vertices \(0,\ldots,9\), grouped by their computed dual-graph distance from `0127`. Each four-digit string denotes a tetrahedron; adjacency means sharing exactly three vertices.

```text
0: 0127
1: 0257 1237
2: 0258 1367
3: 0568 1368
4: 0368 1568
5: 0348 1569
6: 0349 1459
7: 3459
```

Thus `0127` and `3459` are at distance seven; all-pairs distances give diameter seven. For face sizes \(0,1,2,3,4\), the face counts and the counts with connected induced facet stars were both \((1,10,37,40,14)\), certifying normality. For each face \(\sigma\), comparing the residual facets \(F\setminus\sigma\) with the maximal cliques of the link graph gave nonflag-link counts \((1,0,0,0,0)\). Only the empty face has a nonflag link: `013` is absent although `01`, `03`, and `13` are present. Hence \(\mathrm{fd}=1\).

**For every \(t\ge1\), the Hirsch excess is exactly \(t\).** Take \(t\) copies and identify `(3,5,9)` of each copy with `(0,1,7)` of the next, in order, with no other identifications. The two seam triangles belong uniquely to `3459` and `0127`, respectively, so each seam adds exactly one dual bridge. It connects the two induced facet stars of every face in the seam. Each shared vertex link is a union of two flag links along an edge, with no edges between vertices exclusive to opposite sides; it remains flag. The first copy’s `013` remains missing.

From the first `0127` to the last `3459`, every path must cross all \(t-1\) bridges and traverse distance seven in each block. No pair can be farther apart, since each block has diameter seven. Thus \(n=7t+3\) and \(\mathrm{diam}=8t-1=(n-4)+t\). The maximum dual degree stays three: each bridge endpoint had degree two in its block. Direct enumeration confirmed these results for \(t=1,2,3,4,8,16\).
