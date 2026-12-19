REPORT:

**No counterexample.** Every eligible gluing of two simple-boundary triangulated disks with at most 11 vertices each, along a path of 3–5 vertices and with glued order at least 16, had \(D^*(G)=0\). This rules out the hypothesis in that range: a counterexample from such a gluing must have at least one side with **12 or more vertices**. It does not settle Conjecture 1.4.

| Seam vertices | Eligible unordered marked pairs | Empty joins | Seam colors sufficient across all pairs, up to relabeling |
|---:|---:|---:|---|
| 3 | 433,740,851,346 | 0 | `012` alone |
| 4 | 280,926,494,148 | 0 | `0123`, `0102`, `0121`; no two patterns suffice |
| 5 | 139,299,012,926 | 0 | A list of 13 patterns sufficed |

These are **853,966,358,420 marked pairs**, not that many nonisomorphic graphs. The test excluded shared seam chords, imposed neither properness nor satisfaction on the seam before gluing, and joined only rows with identical seam colors. It kept the neighbor-color masks **jointly** across seam vertices, so credit at different vertices had to come from the same assignment on each side. A separate five-vertex-seam test of **29,523,030,339** eligible unordered pairs of face-guarded disks, with glued orders 17–29, also had no empty join.

**Rebuildable tight case.** Let side A be vertex 7 joined to every vertex of the path \(0,1,\ldots,6\). Start side B with rim \(0,1,2,3\) and hub 4. Insert vertices \(5,6,7,8,9,10\), respectively, into faces \((0,1,4),(1,2,4),(1,2,6),(2,4,6),(4,6,8),(6,8,9)\), joining each new vertex to all three corners. Reflect B and identify its path \(0,1,2\) with A’s equal labels; add 5 to every other B label.

This 16-vertex graph has **exactly 2,755,584 unrestricted valid labeled colorings**, all with three distinct seam colors. Each of `000`, `001`, `010`, and `011` has count zero. An independently checked coloring in vertex order \(0,\ldots,15\) is `3121001300030100`; its open-neighborhood color counts are \((3,3,3,3,3,3,2,4,3,3,3,3,3,3,3,3)\), with the 2 at a degree-two vertex. Thus four of the five seam patterns can fail without yielding a counterexample.
