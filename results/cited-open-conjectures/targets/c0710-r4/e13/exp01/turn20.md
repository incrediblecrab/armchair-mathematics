REPORT:

**No counterexample. The 57-term hypothesis holds:** the exhaustive search left **zero** 13-index masks. Consequently \(Q(N)=Q(N;24,1)=12\) for \(52\le N\le57\). This settles the tested lengths, not the conjecture for every \(N\ge6\).

**Checkable upper-bound certificate.** Reverse to \(q>0\), shift the first selected hit to index 0, and select exactly 13 indices in \([0,56]\). No benchmark-overlap condition or previously reported length bound was used. A window containing zero needs no curve argument: writing \(q=su^2\) with \(s\) squarefree, its square offsets from zero are \(sj^2\), giving at most \(1+\lfloor\sqrt{56}\rfloor=8\) hits.

| Certificate component | Primitive shapes | Distinct placements | Exact result |
|---|---:|---:|---|
| Rank-zero quartets | 226 | 9,048 | The only nonconstant positive-square realization in canonical orientation was slope \(1\) on \(\{0,3,8,35\}\). Its 44 oriented placements scored 7 hits in 28 cases and 8 in 16, counting zero. |
| Forbidden sextuples | 1,280 | 34,314 | Split 2-descent gave one rank-zero bound and 1,279 rank-one bounds, with no incomplete local images. The residue-disk certificates exclude a simultaneous square realization. |

**Arithmetic replay correction.** Six original primes did **not** certify their claimed nonzero differential at infinity. The replacement certificates below preserve all six placement clauses. Here \(n\) is the order of the infinity-point class \(D\) modulo \(p\); the last column is \(\log(nD)/p\bmod p\) in the basis \((1,X)dX/(2Y)\).

| Sextuple, initial 0 omitted | \(p\) | \(n\) | Log coordinates |
|---|---:|---:|---|
| 1, 2, 19, 30, 38 | 31 | 138 | (3, 5) |
| 1, 6, 12, 50, 56 | 23 | 70 | (22, 16) |
| 2, 16, 33, 35, 56 | 29 | 106 | (2, 12) |
| 2, 29, 43, 44, 52 | 67 | 12 | (59, 43) |
| 3, 14, 29, 31, 43 | 37 | 154 | (23, 3) |
| 5, 10, 33, 34, 44 | 37 | 66 | (29, 8) |

For five replacements, square ratios permit only the two infinity disks, and the nonzero second log coordinate certifies that each contains only its known point. For \(\{0,3,14,29,31,43\}\) at 37, there is also the disk \(z\equiv3\). There \(X=1\bmod37\), so the annihilating differential has coefficient \(3-23X=17\bmod37\), nonzero. Its only rational point is the branch point \(z=3\), where the terms at offsets 0 and 14 have opposite signs.

**Combinatorial replay.** Turn 17 contains the complete shape manifests; the six corrections change proof primes, not shapes. Expand by translation, positive integral dilation, and reflection. The resulting 43,362 forbidden masks, sorted and encoded as little-endian `uint64`, have SHA-256 `ebd91a047a2a8bb412148b3e45a9b5aca0b14c0150710582e6ca337e673f0a46`. The independent increasing-index traversal in turn 16 left 1,730 masks after the quartets and first 969 sextuples, and **none** after the last 311.

The matching lower bound is explicit: \(1+24i\) is square at indices \(\{0,1,2,5,7,12,15,22,26,35,40,51\}\). All twelve already fit in 52 terms; the next hit is at index 57, outside the tested window.
