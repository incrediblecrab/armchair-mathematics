REPORT:

**The nonagonal-host hypothesis is false.** No spanning subgraph \(H\) of the bisected nonagonal bipyramid has an odd subdivision \(G\) of odd girth at least \(9\) with \(3|V(G)|>7\alpha(G)\). This excludes the proposed unit-weight counterexample, not a counterexample using nonuniform weights or a different host.

The 38-vertex, 108-edge host has exact independence number \(13\). Writing \(a=\alpha(H)\) and \(R=\sum_e s_e\), the proposed margin is \(114-7a-R\). Hence only four values of \(a\) can succeed. The direct edge-assignment SAT searches timed out; the exclusion comes instead from an exhaustive disk computation and a face-count bound:

| \(a\) | Largest \(R\) with positive margin | Odd-face cap | Maximum reduced face excess | Excess needed |
|---:|---:|---:|---:|---:|
| 16 | 1 | 8 | 6 | 19 |
| 15 | 8 | 12 | 10 | 19 |
| 14 | 15 | 16 | 13 | 19 |
| 13 | 22 | 20 | 16 | 19 |

**Why the face caps apply.** Connect components by bridges if necessary; this preserves odd girth and cannot increase \(\alpha\). For the resulting graph with \(n=38+2R\) vertices and \(m\) edges, Lemma 1 with unit edge costs gives \(m\ge 9(n-2\alpha(G))\ge 9(38-2a)\): deleting at most \(m/9\) vertices leaves a bipartite graph. If \(f\) faces are odd, counting face lengths and applying Euler’s formula gives \(2m\le 4n-8-5f\). Together these give the third column.

**What was checked exactly.** A positive margin would imply \(\chi_f(G)\ge n/\alpha(G)>7/3\). Take a smallest fractional counterexample among plane graphs of odd girth at least \(9\) under the applicable odd-face cap. It is 2-connected, since fractional colorings of blocks can be scaled and matched at cutvertices. By the Klostermeyer–Zhang plane folding lemma it must have all faces of length \(9\): a face of another length permits a smaller homomorphic image preserving odd girth at least \(9\). The fold splits off a digon, and suppressing parallel edges cannot increase the odd-face count.

By Corollary 1, this 9-angulation must contain a connected subgraph \(Q\) with \(7|E(Q)|>9|V(Q)|\); stripping leaves preserves the inequality. A face of \(Q\) of perimeter \(h\) contains some positive number \(r\) of angulation faces, with \(h\equiv r\pmod 2\). Odd \(h\) is at least \(9\). Facial walks of length \(4\) or \(6\) are simple cycles: minimum degree two forbids an immediate reversal, and a repeated vertex would give a closed segment of length at most three.

Two disk checks sharpen the even-perimeter bounds:

- For \(r=2\) and \(h=4\) or \(6\), the disk is its boundary plus one path of length \(7\) or \(6\), respectively. Both lengths admit **all 1,225 ordered endpoint pairs** of triples from \([7]\). This extends to every scale \(M\): a two-edge move can replace up to \(M\) colors of a \(3M\)-set, so six edges suffice between arbitrary endpoints; seven suffice by reserving a final edge.
- For \(r=4,h=4\), the disk has 17 vertices and 20 edges. Starting from the boundary square and adding three open ears exhausts the 2-connected disks: each ear splits one face into two. Of 4,560 enumerated decompositions, 2,600 passed the odd-girth test, giving **55 distinct embedded disks** up to reflection and isomorphism. Direct coloring on all 17 vertices verified **all three boundary states for every disk**: equal opposite pairs, or either one of the two opposite pairs differing by one color. This also covers every \((7M:3M)\) boundary: if the two opposite-pair deficits are \(x,y\), disjointness gives \(x+y\le M\), so use \(x,y,M-x-y\) copies of the corresponding base states.

Thus each such disk could be removed and its exterior coloring extended back, contradicting minimality. The resulting minimum perimeters are \(9\) for odd \(r\), \(8\) for \(r=2\), \(6\) for \(r=4\), and \(4\) for other even \(r\).

Finally, Euler’s formula on \(Q\) gives \(\sum_{\text{faces}}(9-h)=18+7|E(Q)|-9|V(Q)|\), so the required excess is **at least 19**. Enumerating all integer partitions of each possible folded face count under the four caps gives the maxima **6, 10, 13, 16** in the table. None reaches 19. The hypothesis is therefore excluded across its full parameter range; Conjecture 1 remains unresolved.
