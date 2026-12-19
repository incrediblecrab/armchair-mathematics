REPORT:

No counterexample. Every finite assembly grown by attaching a fresh block from the tested libraries along one label-matched facial triangle at a time admits an **unscaled** \((2k+1:k)\)-coloring. This rules out the proposed matched pairs, multi-face stars, and \(K_4\) centers, as well as arbitrarily deep recursive gluings of these blocks.

| \(k\) | Block profiles tested, up to core automorphism | Rooted extensions verified in the final round | Coloring |
|---|---|---:|---|
| 4 | 3,763 pentagonal bipyramids, 5 octahedra, all 216 eligible \(K_4\) profiles | 195,486; zero failures | \((9:4)\) |
| 5 | 26 pentagonal bipyramids, all 475 eligible \(K_4\) profiles | 12,399; zero failures | \((11:5)\) |

The bipyramid and octahedron libraries use cut-irreducibility with **positive residual labels**. For each rooted block, the search fixed the eight integer color counts on its ordered boundary triangle and sought one terminal coloring satisfying \(p_e-1\le k-|S_u\cap S_v|\le p_e\) on every edge. A boundary law survived only if **every** matching rooted block could extend it while leaving surviving laws on **all** other faces simultaneously. At the fixed point, every block also had a valid starting coloring. Equal counts in all eight classes let one permute a child’s palette to agree exactly on the seam. Induction therefore colors the assembly, and the overlap inequalities extend the coloring along each path pair, installed once per core edge.

There were genuine precoloring failures: at \(k=4\), 104 initial rooted instances failed, eliminating 12 law orbits. But no center was left without a coloring. At \(k=5\), the law-orbit count stabilized at \(214\to158\to147\to143\to143\), with all 32 triangle types still represented.

As a direct check on the expanded graphs, a \(k=4\) bipyramid with leaves on all ten faces, using nine distinct leaf profiles, had 1,262 vertices and 1,485 edges. It was planar, parity-double-cover BFS gave odd girth exactly 11, and the \((9:4)\)-coloring was verified on every edge. **The triangular-gluing hypothesis is ruled out for these libraries; Conjecture 1 in general remains unresolved.**
