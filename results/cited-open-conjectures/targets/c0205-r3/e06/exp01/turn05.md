REPORT:

**No order-13 counterexample exists for \(k=3\), using the paper’s forest and fragment-disjointness lemmas.** The branch bounds reduced the search to 11,769 degree-labeled heavy-forest orbits. Only 70 reached the simultaneous witness test; all 70 were UNSAT, with no timeouts. This rules out order 13, not the possibility of a counterexample at larger orders or other \(k\).

| \((a,b;t)\) | \((q,h,m)\) | Trees | Forest orbits | Leaf rejection | Empty witness domain | Disjointness rejection | Final UNSAT |
|---|---|---:|---:|---:|---:|---:|---:|
| \((5,8;0)\) | \((3,11,47)\) | 2 | 865 | 865 | 0 | 0 | 0 |
| \((6,7;0)\) | \((3,11,47)\) | 2 | 4,191 | 4,191 | 0 | 0 | 0 |
| \((6,7;0)\) | \((4,11,46)\) | 2 | 541 | 538 | 3 | 0 | 0 |
| \((6,7;0)\) | \((3,10,46)\) | 3 | 1,202 | 1,045 | 45 | 44 | 68 |
| \((6,6;1)\) | \((2,12,46)\) | 2 | 4,970 | 4,956 | 12 | 0 | 2 |

**Coverage.** Each tree has excess at most nine, whereas total excess is \(2(m-39)\ge14\). Thus the number of trees \(c\) is at least two. Combining \(m=52-2t-c-q\) with \(m\ge52-\min(a,b)\) gives \(q\le\min(a,b)-2t-c\). Together with \(q\ge3-t\), this leaves exactly the five rows above up to reversal. The orbit count uses side-preserving isomorphisms, with degree excess and the two copies of the high-both vertex marked when applicable.

**The decisive obstruction was at leaves.** At a tail leaf \(x\), equality in the branch bound, \(|U|-1=\delta(x)\), forces \(x\) to send an arc to every vertex of \((U\setminus\{x\})\cup S\). All those vertices have indegree three because \(x\to y\) is its only heavy arc. If \(\delta(x)=1\), the other vertex of \(U\) also has outdegree at most three: it cannot send into \(W\). That would give a \((3,3)\) vertex. When \(t=0\), tightness also forces every vertex of \(U\setminus\{x\}\) to have an isolated high-out copy: none can send a heavy arc within \(U\cup S\) or any arc into \(W\). Reversing gives the head-leaf test. Charging one unit of slack for each leaf that cannot be tight rejected 11,595 orbits, including the entire \((5,8;0)\) case.

For the remaining 174 orbits, the search enumerated two-vertex separators and shores in the branch-size intervals. Sixty had a heavy arc with no degree-compatible sole-crossing cut; another 44 failed pairwise shore disjointness. For the last 70, exact degrees, simultaneous heavy-arc witnesses, and necessary connectivity cuts for the degree classes were already inconsistent **before** any further connectivity cuts were added. There is no surviving arc list or candidate counterexample.
