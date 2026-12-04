REPORT:

**No counterexample exists in the tested range.** All 22,296 dihedral orbits of partially stellated triangulated 7- through 10-gons admit a valid 4-coloring. This rules out the hypothesis for these polygon sizes but does not settle Conjecture 1.4.

| Polygon size | Triangulation orbits | Marked orbits, all SAT | SAT orbits with an unmarked-face-free requirement* | Labeled instances covered |
|---:|---:|---:|---:|---:|
| 7 | 4 | 104 | 49 | 1,344 |
| 8 | 12 | 568 | 292 | 8,448 |
| 9 | 27 | 3,096 | 1,730 | 54,912 |
| 10 | 82 | 18,528 | 11,017 | 366,080 |

\*These 13,088 orbits have an original vertex of polygon degree at least 3 incident to **no marked face**. They are not covered by the direct three-color construction in the notes.

Markings were quotiented only by the stabilizer of their triangulation. For each size and each number of marked faces, orbit sizes summed to the full labeled count. No edge-properness clauses were imposed. Every SAT assignment was checked by counting distinct colors in each vertex’s final open neighborhood and comparing with \(\min\{\deg(v),3\}\).

For example, take the heptagon \(0,\ldots,6\) in cyclic order, add diagonals \(02,03,04,05\), and insert vertex \(7\) into face \(012\). In vertex order \(0,\ldots,7\), a verified coloring is \((2,0,3,1,1,0,0,0)\), with open-neighborhood color counts \((3,3,3,3,3,3,2,3)\).
