REPORT:

**No counterexample exists at either smallest possible order.** Every strongly \(k\)-connected candidate had at least five arcs whose individual deletion preserved strong \(k\)-connectivity.

| \((k,n)\) | Candidates with matching fixed | Strongly \(k\)-connected | Dispensable arcs per strong candidate | Minimal |
|---|---:|---:|---|---:|
| \((2,6)\) | 49 | 49 | All 49 had exactly 5 | 0 |
| \((3,8)\) | 12,544 | 12,543 | 315 had exactly 6; 12,228 had exactly 7 | 0 |

The search exhausts both orders. At \(n=2k+2\), avoiding a \((k,k)\) vertex forces the low-outdegree and low-indegree classes \(P,Q\) to partition the vertices equally, by the paper’s \(k+1\) bounds. The \(P\to Q\) arcs need a vertex cover of size at least \(k\), since deleting a smaller cover would block all paths from surviving \(P\) to surviving \(Q\). Thus \(q\ge k\). The outdegree excess on \(Q\) gives \(h-q\ge k+1\), while the heavy-arc forest gives \(h\le 2k+1\). Equality follows throughout: the \(k\) light arcs form a matching, and the \(2k+1\) heavy arcs form a spanning tree. After fixing the matching by relabeling, the enumeration covered every internal omission and every tree with the required degrees.

For each candidate, forward and reverse reachability from one surviving root tested strong connectivity after every deletion of fewer than \(k\) vertices. For each heavy arc \(xy\) of each passing candidate, the search deleted \(xy\) and tested whether any allowed vertex deletion blocked \(x\) from reaching \(y\). Every non-heavy arc was critical by its tail’s outdegree or its head’s indegree.

The smallest-order counterexample hypothesis is ruled out. The result agrees with the quoted \(k=2\) theorem; a counterexample to the proposed \(k=3\) extension would need **at least nine vertices**.
