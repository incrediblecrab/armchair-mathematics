REPORT:
No counterexample exists in the full \(k=3,n=14\) two-hub case. **Every strongly 3-connected completion has at least five removable heavy arcs.** This excludes the family, not the higher-\(k\) analogue in general.

The enumeration covered all connected, simple, balanced \(8+8\) augmented high blocks \(K\) with 17 edges, up to isomorphism and exchange of sides. A mark pair consists of two disjoint edges whose deletion leaves a spanning tree.

| Core of \(K\) | \(K\) classes | Mark-pair orbits |
|---|---:|---:|
| Theta | 122,036 | 1,644,698 |
| Figure-eight | 23,143 | 243,622 |
| Dumbbell | 24,357 | 251,871 |
| **Total** | **169,536** | **2,140,191** |

**Why every mark orbit fails:** A critical heavy arc must be the unique cell crossing a cut after two vertex deletions. Let its shores contain \(i\) high and \(a\) low rows, and \(j\) high and \(b\) low columns. Then \(i+a+j+b=12\). Enumerating these four integers subject to augmented degree five at high copies and expansion by three for the selected low copies left 17 possible shapes. Every shape has
\[
i\ge3,\qquad j\ge3,\qquad \max(i,j)\ge6.
\]

Two critical arcs with the same head have disjoint row shores. This follows directly from expansion: each row shore \(A\) has \(|N(A)|=|A|+3\). If two such shores intersected, their common head would lie in both neighborhoods but not in the neighborhood of their intersection. Their union omits at least three of the head’s five neighboring rows, so expansion applies to the union as well. Inclusion–exclusion would then give \(|N(A_1\cup A_2)|\le |A_1\cup A_2|+2\), a contradiction. The column argument is symmetric.

Thus no copy is incident with three critical heavy arcs: their disjoint shores would need at least nine high copies on one side. Nor can a critical edge join two copies each incident with two critical edges: its own shores would then have \(i,j\le8-3=5\). The critical heavy edges therefore form components of at most two edges each. On 16 copies they account for at most 10 of the 15 heavy arcs.

For the requested **\(\Theta(3,5,9)\)** starting block, the result is sharper: no allowed shore shape isolates even one \(K\)-edge. The 31 internal mark pairs give 17 orbits; including endpoint placements gives 81 pairs in 42 orbits. Every orbit admitted a strong completion. One completion per orbit was checked directly on all 106 vertex-deletion sets and all 50 arcs: **exactly 35 arcs were critical, and all 15 heavy arcs were removable.**
