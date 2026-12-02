REPORT:
No counterexample: **all 571 inequivalent selections** in the 112 connected simple cubic skeletons through order 12 produced \((1^2,2^4)\)-colorable semiblowups. The hypothesis is ruled out for this census, not for larger skeletons.

| Selected cycles | Selections before symmetry | Automorphism orbits | Verified SAT |
|---|---:|---:|---:|
| Two vertex-disjoint triangles | 145 | 85 | 85 |
| One 5-cycle | 390 | 178 | 178 |
| One 7-cycle | 795 | 308 | 308 |

The SAT instances imposed exactly one color per edge and only the line-distance conflicts, with no boundary rule or prescribed 2-factor. Every assignment was checked directly: each color class had disjoint endpoints, and for colors 2–5 those endpoints induced exactly the assigned edges.

**54-vertex prism certificate.** Use triangles \((0,1,2)\) and \((3,4,5)\), joined by \((i,i+3)\) for \(i=0,1,2\). Expand both triangles in the listed order and direction. Number the six successive blocks from vertex 6 onward, using local order \(u_1,u_2,u_3,u_4,v_1,v_2,v_3,v_4\) and the specified port joins. In lexicographic edge order, smaller endpoint first, the coloring is:

`015041051142131025104320101054103201010431012010025104320101054103201010431012010`

For colors 0–5, the class sizes are \((27,24,9,7,8,6)\), covering all 81 edges. The exact minimum within-class line-graph distances are \((2,2,3,3,3,3)\), meeting every threshold.
