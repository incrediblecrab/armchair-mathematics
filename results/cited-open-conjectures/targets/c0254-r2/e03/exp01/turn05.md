REPORT:
Every tested block retained **M or F**. The hypothesis survived the full search; no counterexample to Conjecture 1.2 emerged. The stronger claim that every cyclic root block retains **M** is false.

| Family | Decorations tested | M only | F only | Both | Neither |
|---|---:|---:|---:|---:|---:|
| Rooted cycles, lengths 3–18 | 262,140 | 19 | 0 | 262,121 | 0 |
| Simple subdivisions of bridgeless cubic multigraph kernels through order 6 | 20,481,619 | 2,439 | 5 | 20,479,175 | 0 |

The kernel search covered all eight kernels, including parallel-edge kernels, with one root and up to eight decorated vertices. Counts use one representative per rooted **undecorated** shape, then every A/B assignment. The dynamic program computed full port tables: for a block vertex of sign \(s\), the vertex plus its A gadget contributes zero; with B it contributes \(2s\), or alternatively zero if both block neighbors have the opposite color. Tracking root load separately gave 242 distinct cycle tables and 676 distinct kernel tables.

**Smallest F-only example found (19 vertices):** Start with \(K_{2,3}\), root one of its three degree-2 vertices, and attach one A by a bridge to each of the other two. Its exact black-root table is \((\{-1\},\varnothing)\) at loads 0 and 1. Indeed, if the two degree-3 vertices had opposite colors, each of their three common neighbors would match one of them, forcing one degree-3 vertex to have load at least two. So they have the same color, and all three common neighbors must have the opposite color. A black root therefore forces both degree-3 vertices white and has load zero. Each decorated vertex cancels its A gadget’s imbalance, leaving \(D=1-2=-1\), which is attained.

Thus **F is necessary** for the proposed invariant. No table met the missing-both condition for testing hub triples or bridge joins. This is bounded evidence for the invariant, not a proof of the conjecture.
