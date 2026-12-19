REPORT:
No counterexample occurs among single-vertex deletions of 5-connected planar triangulations on 12–18 vertices. All **121 deletion orbits** across **22 nonisomorphic parent triangulations** had \(S>0\). Here \(S\) counts valid four-colorings with one surviving vertex fixed to color `00`; properness was not imposed.

| Parent vertices | Parents | Deletion orbits | Minimum \(S\) | Maximum \(S\) |
|---:|---:|---:|---:|---:|
| 12 | 1 | 1 | 55,530 | 55,530 |
| 13 | 0 | 0 | — | — |
| 14 | 1 | 2 | 618,804 | 918,906 |
| 15 | 1 | 3 | 2,259,828 | 3,842,886 |
| 16 | 3 | 8 | 5,689,698 | 14,330,568 |
| 17 | 4 | 28 | 21,856,440 | 58,860,108 |
| 18 | 12 | 79 | 52,232,304 | 217,341,306 |

The parent search was exhaustive in this range: Euler’s formula forces a degree-5 vertex in every 5-connected triangulation. Removing it exposes a pentagonal disk. The enumeration generated these disks by peeling boundary triangles, restored the degree-5 vertex, filtered for 5-connectivity, and then tested **every** vertex orbit, not just degree-5 deletions. Each count used the integer Walsh–Hadamard formula \(S=L^{-1}\sum_t\widehat{1_B}(t)^3\). Direct XOR-pair enumeration independently gave the same icosahedral control count, 55,530.

The smallest **fraction** of valid colorings occurred for the 18-vertex parent with graph6 encoding ``QhfBKWFAWD`B?bA@b?GCFK_Nw??``. Delete vertex 4 and fix vertex 17 to `00` (zero-based labels). This gives \(|B|=15,994\) and exactly **52,232,304 of \(4^{16}\)** colorings valid, about **1.22%**, down from 5.30% for the icosahedral deletion. The deletion hypothesis is ruled out through order 18; the decreasing fraction alone is not evidence that the count reaches zero at larger orders. The general conjecture remains unsettled.
