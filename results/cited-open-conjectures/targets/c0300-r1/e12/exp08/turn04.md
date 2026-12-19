REPORT:
**No counterexample.** All 100 facial-order pole alignments for each equator type are planar, triangle-free, and subcubic. The \(B\) construction has \(\chi_f=8/3\) in every alignment; the \(C_{16}\) construction has \(\chi_f=5/2\) in every alignment. The two poles change the independence number in some cases, but never obstruct the required distribution.

| Equator | \(n\) | Exact \(\alpha\) by labeled alignment | Lower certificate \((W,A)\) | Upper certificate |
|---|---:|---|---|---|
| Five shifted \(B\) patches | 82 | 33 in 60; 34 in 40 | \((40,15)\): unit weight on the five 8-vertex cores | 8 independent sets covering each vertex exactly 3 times |
| Five \(C_{16}\) patches | 102 | 43 in all 100 | \((5,2)\): unit weight on the pentagon \(0,1,2,14,15\) in one patch | 5 independent sets covering each vertex exactly twice |

**Rebuildable upper certificates.** Each hex byte is one vertex mask, in local vertex order. Choose one bit position uniformly and take all vertices carrying it. The five equator masks below work unchanged across all 100 alignments of their respective poles.

| Site | \(B\) equator | \(C_{16}\) equator |
|---:|---|---|
| 0 | `07833858a85443a4518658a2` | `050a140a051205180518030c11060912` |
| 1 | `584c83a285322c51689429c4` | `0a1409120c110c030c03140a05180611` |
| 2 | `a88a455407709229b00e6186` | `030c110c031403180318060912050a14` |
| 3 | `545883a1a807344a51a807b0` | `18050a140906091209120518030c1106` |
| 4 | `b0a443494c138c3292499468` | `120c11061805180318030c1209140a05` |

Use the logged 11-vertex pole \(P\) with port list \(L=(3,5,7,9,10)\). At each pole independently, site \(i\) attaches to \(L[(a+di)\bmod 5]\), for \(0\le a<5\) and \(d=\pm1\). Choose the first template below admitting a permutation of its bit positions that makes the endpoint masks disjoint on all five attachment edges; use the lexicographically first such permutation.

| Equator | Pole templates, in order |
|---|---|
| \(B\) | `458a512c9249b00b64132c`, `8c43a845328c700b340b54`, `251ae015c22cd02a856807` |
| \(C_{16}\) | `120906110c110c03140318`, `031805120c110c11060912`, `110a140906110c12051803` |

The exact permutation count was positive for every side and alignment. All internal and seam edges have disjoint masks. In the \(B\) certificate, **every one of the eight rows takes exactly three vertices from every core**. The unrestricted closed-ring transfer independently gave \(A=15\), so \(8A=3W=120\), not a strict violation. This rules out the proposed family, not the general conjecture.
