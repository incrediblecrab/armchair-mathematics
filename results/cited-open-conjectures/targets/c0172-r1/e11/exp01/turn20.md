REPORT:

**No counterexample was found.** Nonempty bad terminal sets can survive every required noncrossing color swap, but **none of the 5,596,082 tested single-interface records admits a planar exterior that forces a bad row**. This rules out the proposed obstruction on the tested families, not Conjecture 1.4 in general.

| Contact geometry | Records tested | Records ruled out |
|---|---:|---:|
| Open contact arc on the core’s outer walk | 5,003,766 | 5,003,766 |
| Closed contact around one active face | 592,316 | 592,316 |

For every record, the computation certified a planar cap whose possible terminal rows were disjoint from the **original** bad set, even before swap deletion. This rules out *every* planar exterior on the same disk interface, not just the exteriors enumerated: glue the cap opposite the exterior and apply the Four Color Theorem. The common terminal row then extends to an arbitrary, not necessarily proper, coloring of the core meeting each open-neighborhood demand at its actual degree. Properness is used only for the auxiliary constraints.

**A five-terminal example shows why swap survival is not enough.** Take core vertices \(0,\ldots,7\), join \(0\) to \(1,\ldots,7\), and add the triangle on \(5,6,7\). In cyclic order, the five terminals have core-neighbor sets \(\{1\},\{0,1,2\},\{0,2,3\},\{0,3,4\},\{0,4,5\}\). Among cyclically proper rows, up to color relabeling, enumeration of all \(4^8=65{,}536\) core maps per row gave:

| Terminal rows | Valid core maps per row |
|---|---:|
| `01023`, `01203`, `01213`, `01231`, `01232` | 0 |
| `01012`, `01021`, `01201`, `01202` | 2,560 |
| `01212` | 2,544 |

All five zero rows survive swap deletion. But a pentagonal wheel cap admits **exactly the other five rows**: its hub needs a color absent from the rim. As a direct check on an assembled near-triangulation, add the terminal cycle and its hub, then center each of the five hub triangles. Counting labeled colorings from the paper’s unrestricted definition gives **271,613,952**, not zero.

The census represented 641 of the 822 connected planar eight-vertex abstract cores with deficit \(\sum_u\max(0,3-\deg_{G[U]}(u))\ge6\). The record counts are not counts of distinct graphs, and the census does not establish coverage of every realization of the 215 previously unresolved cores. The evidence favors the conjecture within the tested single-interface geometries.
