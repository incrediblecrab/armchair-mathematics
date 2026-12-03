REPORT:

No counterexample exists among graphs whose branching kernel has at most **11 edges**, regardless of chain lengths. The exact search covered **93,674** nonisomorphic kernels and **1,163,410,000** representative length assignments up to symmetry. This supports \(R\ge\mathrm{rad}\) outside even paths, but does not settle it for larger kernels.

**The chain reduction is valid.** Subdividing an edge of an already subdivided chain twice adds two \((2,2)\) contributions, so \(R\) increases by exactly one. To bound the radius increase, take a BFS tree rooted at an old center of radius \(r\). If the edge belongs to the tree, subdividing it twice gives a spanning tree of diameter at most \(2r+2\), hence radius at most \(r+1\). If it does not, the old tree still reaches every old vertex within \(r\), and each new vertex is adjacent to an old endpoint. Thus \(R-\mathrm{rad}\) cannot decrease under lengthening by two. Shortening to the proposed representatives therefore preserves any strict violation.

The sharp gaps over **all chain lengths** in the tested branching kernels were:

| Kernel class | Minimizing graph | Exact \(R-\mathrm{rad}\) |
|---|---|---|
| Tree | Three arms of lengths \(1,1,2\) at one vertex | \(\displaystyle \frac{2}{\sqrt3}+\frac1{\sqrt6}+\frac1{\sqrt2}-2>0\) |
| Contains a cycle | Triangle with one leaf attached at each of two distinct vertices | \(\displaystyle \frac{2}{\sqrt3}+\frac13+\frac{2}{\sqrt6}-2>0\) |

Both witnesses have radius \(2\). The search certified all but **1,934** representative orbits using spanning-tree leaf bounds and integer-square-root bounds; for the remaining orbits it computed every eccentricity and evaluated the degree-pair sum. Paths and cycles have no branching vertex and are handled directly: even cycles attain equality, and only even paths of order at least four have negative gap.
