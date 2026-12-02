REPORT:
**No counterexample exists at either tested order.** Every minimally strongly 2-connected digraph on 6 vertices has a \((2,2)\) vertex, and every minimally strongly 3-connected digraph on 8 vertices has a \((3,3)\) vertex.

| \((k,n)\) | Candidates with fixed forward matching | Strongly \(k\)-connected | Distribution by number of critical reverse-tree arcs | Minimally strongly \(k\)-connected candidates |
|---|---:|---:|---|---:|
| \((2,6)\) | 49 | 49 | 0 critical: 49 | 0 |
| \((3,8)\) | 12,544 | 12,543 | 0 critical: 12,228; 1 critical: 315 | 0 |

**Why the search is exhaustive.** At \(n=2k+2\), the paper’s separate degree bounds force \(X\) and \(Y\) to partition the vertices into two sets of size \(k+1\) if there is no \((k,k)\) vertex. Connectivity gives \(q\ge k\), degree counting gives \(h\ge q+k+1\), and the heavy-arc forest bound gives \(h\le 2k+1\). Thus \(q=k\) and \(h=2k+1\). The forward arcs form a matching: if two shared an endpoint, at most \(k-1\) vertices could cover them all, blocking every path from the surviving \(X\) to the surviving \(Y\). The reverse arcs form a spanning tree. After fixing the matching by relabeling, the computation enumerated every such tree and every degree-compatible internal omission pattern.

**Exact test.** For every candidate and every \(|S|<k\), forward and reverse reachability from one surviving root tested whether \(D-S\) was strongly connected. For each strongly \(k\)-connected candidate and each reverse-tree arc \(uv\), the computation then tested whether some such \(S\) avoiding \(u,v\) destroyed reachability from \(u\) to \(v\) in \(D-uv-S\). Minimality required all five reverse arcs to be critical for \(k=2\), or all seven for \(k=3\); the observed maxima were zero and one, respectively.

The smallest-order search is exhausted. It supports the \(k=3\) analogue at order 8 but does not settle it: any \(k=3\) counterexample must have **at least 9 vertices**.
