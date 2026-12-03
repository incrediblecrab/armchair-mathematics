REPORT:
No counterexample occurs in either splice family. The 22-vertex search attained exactly **2 of 17** critical heavy arcs. In the 28-vertex family, every strongly 3-connected completion has at least three removable heavy arcs.

All **15,792** eight-by-fourteen pairings passed all **254** vertex-deletion checks, and **6,848** survived the retained-arc bypass screen. Testing every pairing, including those rejected by the screen, gave the exact distribution:

| Simultaneously critical heavy arcs | Pairings |
|---:|---:|
| 0 | 4,320 |
| 1 | 8,208 |
| 2 | 3,264 |

One maximizer is rebuilt by numbering the eight-vertex block \(a_0,\ldots,a_3,b_0,\ldots,b_3\) as \(0,\ldots,7\), adding 8 to the path seed’s labels, and swapping incoming columns **\(0\leftrightarrow8,\ 1\leftrightarrow10,\ 2\leftrightarrow11\)**. Its two critical heavy arcs have the same separator \(S=\{12,21\}\). In \(D-S\), the only arc **leaving** \(\{15,19,20\}\) is \(15\to0\), and the only arc **entering** \(\{9,13,14\}\) is \(16\to9\). For each of the other 15 heavy arcs, its tail could still reach its head after removing the arc and any set of at most two other vertices.

For the two 14-vertex seeds with the prescribed head swaps, allowing independent equal-indegree bijections gave:

| Ports per block | Completions | Survived internal bypass screen | Guaranteed removable heavy arcs if strong |
|---:|---:|---:|---:|
| 3 | 261,072 | 67,904 | at least 7 of 21 |
| 4 | 8,844,696 | 4,629,888 | at least 3 of 21 |

The stronger screen allowed a bypass to leave its home block and return once. For every allocation of at most two deleted vertices, it checked whether the opposite block necessarily connected an available exit to a usable return, regardless of the two bijections. This excluded **every** larger completion from attaining 21/21 without assuming it passed the 407 connectivity checks. The unequal-block splice hypothesis is therefore ruled out for these seeds and port counts; the general \(k=3\) question remains unresolved.
