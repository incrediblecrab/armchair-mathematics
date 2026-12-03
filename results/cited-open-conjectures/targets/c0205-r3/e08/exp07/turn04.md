REPORT:
**The exact maximum is 2 of 10 heavy arcs simultaneously critical.** Every strongly 3-connected digraph in the prescribed order-14 family therefore has at least eight removable arcs. This excludes the entire family, not just the sampled matrices. It does not settle the general \(k=3\) question.

After pairing, label the seven \((d^+,d^-)=(3,4)\) vertices by their high columns and the seven \((4,3)\) vertices by their high rows. This leaves \(\binom73^2 3!=7{,}350\) placements of the three-edge matching. Enumerating sole-crossing cuts with two separator vertices, subject to degree feasibility and necessary expansion on each class, left respectively **294, 1,008, 2,040, 2,328, and 1,680** placements with zero through four individually feasible heavy arcs. For the 1,026 symmetry representatives with at least three, the joint cut-and-degree search ruled out every triple, enforcing expansion on the **paired** vertices. Sampling 512 matrices had found at most one; the exhaustive search attained two.

An attaining digraph on vertices \(0,\ldots,13\) has adjacency row masks (bit \(v\) denotes head \(v\)):
`[140, 352, 25, 529, 98, 70, 42, 14337, 1539, 5380, 2572, 12432, 10384, 1376]`.

It remained strongly connected after all **106** deletions of at most two vertices. Direct arc-deletion checks found **41 of 49** arcs critical: all 39 nonheavy arcs, plus \(7\to0\) and \(8\to1\). Both heavy witnesses use \(S=\{4,13\}\): in \(D-S\), \(7\to0\) is the sole arc leaving \(\{7,11,12\}\), and \(8\to1\) is the sole arc leaving \(\{0,2,3,7,8,9,10,11,12\}\). In contrast, \(8\to0\) is removable: its three bypasses \(8\to1\to5\to2\to0\), \(8\to9\to12\to7\to0\), and \(8\to10\to3\to0\) have disjoint interiors.
