REPORT:

**No counterexample.** For the 11-site coloring rule “red iff cyclic site distance is at most two,” the maximum avoiding order is **exactly 27 for \((9,4)\)** and **exactly 30 for \((10,4)\)**. This excludes every choice of site multiplicities and every vertex order in this family, not just the proposed splits and insertions.

| \((a,b)\) | Conjectured threshold | Site-count profiles passing the clique and density bounds | Profiles up to rotation and reflection | Avoiding profiles |
|---|---:|---:|---:|---:|
| \((9,4)\) | 28 | 1,001 | 56 | 0 |
| \((10,4)\) | 31 | 7,392 | 360 | 0 |

**Why the order search was exhaustive.** Across the eight possible occupied-site supports, the single-copy search found 17,078 circular orders without a blue perimeter; every one admitted the prescribed windows forward or backward. Repeated copies do not invalidate this reduction: if copies of \(x\) form two runs after projection onto \(x\) and its blue neighbors, then \(x,y,x,z\) is a blue perimeter. Thus copies can be packed using adjacent red swaps. The support check verified that these swaps preserve window representability: any putative adjacent red lifts differing by 9–13 have an occupied intermediate lift forced between them. The endpoint DP then excluded all window orders at every cut, testing both red orientations.

**Sharp witnesses one vertex below the thresholds.** Read each word left to right as site labels on vertices \(0,1,\ldots\), using the same red-distance rule throughout.

| \((a,b)\) | Site word | Blue edges | Longest red traversal, low/high first | Blue four-perimeters |
|---|---|---:|---:|---:|
| \((9,4)\) | `100110033335365566669899898` | 210 | 8 / 8 | 0 |
| \((10,4)\) | `100110203334353655666679899898` | 253 | 9 / 9 | 0 |

The 30-vertex word gives **\(R_{\mathrm{ref}}(P_{10}^{\mathrm{alt}},C_4^{\mathrm{mon}})\ge31\)**: its exact red \(P_{10}\) counts are zero in both orientations. Adding all four proposed distinct sites to the 27-vertex seed did not beat this bound: 28,260 of 755,160 fixed-seed layouts avoided blue perimeters, but every one contained a red \(P_{10}\). The 11-site hypothesis is exhausted at these parameters; the unrestricted conjecture remains open.
