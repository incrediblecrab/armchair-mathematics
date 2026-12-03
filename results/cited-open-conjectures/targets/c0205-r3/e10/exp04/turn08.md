REPORT:

**No counterexample. The \(5|3|6\) construction is excluded at \(k=3,n=14\) under the research log’s eleven-profile reduction.** At \(k=4,n=22\), none of 480 tested matrices worked, but that family was not exhausted.

For \(k=3\), the useful simplification was that every critical arc has a **local witness** in the augmented matrix. Its entry is the sole entry of a rectangle \(I\times J\) with \(|I|+|J|=12\). Uncrossing with the two planted zero rectangles of dimension sum 11, then checking the remaining block sizes against minimum matrix degree four, showed that one can choose such a witness with its row shore or column shore contained in a single block.

The SAT searches required simultaneous witnesses for all heavy arcs. The table counts rejected layouts after grouping interchangeable vertices, with reversal multiplicities restored. Here \(a\) counts outdegree-three vertices, \(t\) counts vertices with both degrees above three, and \(s\) counts middle rows matched to left private columns.

| Profiles tested | \(s=1\) | \(s=2\) |
|---|---:|---:|
| \(t=0,\ q=3,\ a=5,6,7\), variable high degrees | 380 | 358 |
| \(t=1,\ q=2,\ a=6\), variable high degrees | 572 | 530 |
| \(t=0,\ q=4,\ h=12,\ a=6,7\) | 274 | 256 |
| \(t=0,\ q=4,\ h=11,\ a=7\) | 142 | 132 |
| \(t=0,\ q=5,\ h=12,\ a=7\) | 142 | 132 |

All **2,918 weighted layout tests** were excluded; no timeout is counted as an exclusion. This does not exclude order-14 digraphs outside the planted blocks.

The best minimally strongly 3-connected thinning still had **four \((3,3)\) vertices**, with an exact matching obstruction. Its zero-based row masks were `[212,204,198,197,59,8219,6171,13060,3616,13056,3360,3168,3232,13184]`. Nine rows have degree four, but only five columns have degree above four: \(\{2,5,6,7,11\}\). Thus every diagonal matching makes at least four low–low pairs. The matching `[2,3,7,0,4,1,12,13,5,9,10,6,11,8]` attains four.

For \(k=4\), all four prescribed heavy entries were protected. Only **7 of 480** thinnings admitted a matching containing every unmarked entry; the best of those still had **13 \((4,4)\) vertices**. Optimizing degrees first reduced that count to **one**, but at that optimum at least **27 removable arcs** remained. Thus protecting four heavy arcs did not come close to protecting all of them while avoiding \((4,4)\). This is negative evidence for the sampled \(k=4\) construction, not a resolution of the general question.
