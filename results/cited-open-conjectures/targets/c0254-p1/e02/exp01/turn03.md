REPORT:

No counterexample. Every triple formed from one-root lobes of order at most 13, extended by arbitrarily long chains of connected two-port blocks of order at most 12, admits a 2-quasi-bisection. This rules out the proposed obstruction in that family, not in cubic graphs generally.

The exhaustive census found 977 rooted lobes with 8 distinct full \((S,F)\) signatures, and 1,617 ordered two-port blocks with 771 distinct transfer tables. Through two attachments per lobe, the search found 46 signatures. Of their 17,296 unordered triples with repetition, 17,294 admitted an exact bisection; the other two attained \(|D|=2\).

The arbitrary-depth certificate is a disjunction: **\(1\in S\) or \(-1\in F\)**. Every seed satisfies the first alternative. For each of the 771 block tables and each alternative, the exact transfer preserved at least one alternative. With a black center, choose all three roots white. If \(m\) lobes use the second alternative, the resulting imbalance is \(D=-2+2m\), which works for \(m=0,1,2\). If \(m=3\), reverse one entire lobe: its now-black root has two white internal neighbors, so the center edge is legal and \(D\) drops from 4 to 2.

The closest example forces \(D=-1\) at a black root, but forces that root to be **free**, not occupied. To rebuild it, start with \(K_{2,3}\). Join each of two degree-two vertices to the subdivision vertex of a separate \(K_{3,3}\) with one edge subdivided; the third degree-two vertex is the root. Join three copies of this 19-vertex lobe to one center. Independent whole-graph SAT enumeration on the resulting 58-vertex cubic graph gave the exact spectrum \(\{-4,-2,2,4\}\): no bisection, but a quasi-bisection.
