REPORT:
**The 21-vertex family is ruled out.** Of all \(3^9=19{,}683\) shift tuples, 10,800 were strongly 3-connected and 8,883 were not. Every strong survivor had **zero** critical heavy types. The histogram for \(0,1,\ldots,7\) critical types was \((10{,}800,0,0,0,0,0,0,0)\).

| Zero internal triangle sums | Strong survivors | Not strongly 3-connected |
|---:|---:|---:|
| 0 | 8,748 | 0 |
| 1 | 1,944 | 6,804 |
| 2 | 108 | 2,079 |

I tested strong connectivity by forward and reverse reachability over all 232 deletion sets \(S\) of size at most two. In each survivor, after deleting each representative heavy arc \(u\to v\), \(u\) still reached \(v\) for every \(S\) avoiding its endpoints. Thus any traversal of the deleted arc could be replaced. Translation covers all three copies of each type: **all 21 heavy arcs were individually removable**, while the other 54 arcs were degree-critical.

For an explicit certificate of nonminimality, take shifts \((0,0,1,0,0,1,0,0,0)\) in order \(A_{12},A_{13},A_{23},B_{12},B_{13},B_{23},B_3\to Z,A_1\to Z,Z\to B_3\). This graph passed all 232 checks. With every vertex below at index zero, deleting \(Z\to A_1\) leaves three internally disjoint replacements:
\[
Z\to B_1\to A_1,\qquad
Z\to B_2\to A_2\to A_1,\qquad
Z\to B_3\to A_3\to A_1.
\]
No two other vertices block all three. Zero triangle sums made strong connectivity less frequent but never made a heavy arc critical in a survivor. There is no counterexample in this family; the general \(k\ge3\) question is not settled by this test.
