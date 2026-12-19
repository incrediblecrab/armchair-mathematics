REPORT:

**Neither heavy-tree profile admits a counterexample.** At \(k=3\), \(n=12\), \(p=0\), \((|X|,|Y|)=(4,8)\), exactly 79,379 cases admitted a degree-feasible witness for each of the 11 heavy arcs separately. None admitted all 11 witnesses in the **same** completion.

| Heavy outdegrees on \(Y\) | Cases up to relabeling preserving \(F\) | Rejected: some \(x\) has indegree \(<4\) | Rejected: some heavy arc has no degree-feasible witness | Rejected: witnesses incompatible | Survivors |
|---|---:|---:|---:|---:|---:|
| \((3,2,1,1,1,1,1,1)\) | 323,496 | 182,478 | 123,806 | 17,212 | 0 |
| \((2,2,2,1,1,1,1,1)\) | 459,430 | 248,723 | 148,540 | 62,167 | 0 |

The enumeration covered all 27 choices of \(D[X]\). With the three-edge matching \(F\) fixed, the two rows represent 74,317,824 and 148,635,648 labeled \((H,D[X])\) choices, respectively.

For each heavy arc \(u\to v\), the test required a partition \(A,S,B\) with \(|S|=2\), \(u\in A\), \(v\in B\), and \(u\to v\) the sole arc from \(A\) to \(B\). This is necessary for criticality in a strongly 3-connected completion: after removing the arc and a witnessing separator, take \(A\) to be the vertices reachable from \(u\). A smaller separator can be padded to size two while retaining \(u,v\). The simultaneous test imposed every arc’s witness requirement on one shared set of \(Y\to Y\) arcs with the prescribed row and column sums. It rejected every remaining case **before** strong connectivity was required. This establishes the proposed exclusion for these two profiles, not the general \(k\ge3\) analogue.
