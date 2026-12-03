REPORT:
**No counterexample among the 64 repairs.** Exactly 37 graphs fail 8-extendability. The other 27 are 8-extendable, but in every one of them **each of the 270 edges between fibers is individually dispensable**. This rules out the proposed family, not the conjecture.

I tested all 112,035 size-14 occupancy profiles, minimizing the labeled perfect-matching count over local vertex selections. The unique inclusion-minimal passing repair is \((K_2\sqcup K_1,K_2\sqcup K_1,K_2\sqcup K_1)\): one internal edge in every fiber. Its minimum degree is 18, and every induced 14-set has at least 62 perfect matchings. All ten internal edges are forced on some 14-set with a matchable exterior. In contrast, after deleting **any one** inter-fiber edge, every 14-set still has at least 31 perfect matchings; this bound is attained. Thus every eight-matching still extends after deletion. The other 26 passing repairs contain this one and retain the same deletion guarantee.

For the 37 failures, the table gives direct certificates at the three maximal failing choices. Use root \(0\), triangles \(123,456,789\), and remaining base edges \(01,04,07,25,38,69\). Fiber types are indexed by their number of edges, in class order (root, root-neighbor, remaining). Each row specifies a 14-set by occupancy in fiber order \(0,\ldots,9\); the only size-two selection is in an edgeless fiber.

| Types | 14-set occupancy | Perfect matchings inside | Cross-only perfect matchings on the 16-vertex exterior |
|---|---|---:|---:|
| \((0,3,3)\) | \((3,3,0,0,3,0,0,3,0,2)\) | 0 | 14,256 |
| \((3,0,3)\) | \((3,0,0,1,0,0,1,3,3,3)\) | 0 | 7,200 |
| \((3,3,0)\) | \((0,0,0,1,0,1,3,3,3,3)\) | 0 | 3,960 |

Every failing choice is contained in one of these three. Removing internal edges preserves its cross-only exterior eight-matchings and cannot make its unmatched 14-set matchable.
