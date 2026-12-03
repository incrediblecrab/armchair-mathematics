REPORT:

**The fused-pentagon reduction holds. No counterexample was found.** Every exterior law with attachment marginals \(3/8\) extends across the patch without changing the exterior law. Thus deleting the patch suffices; there is no need to mix laws from different replacements.

The tested patch is the cycle \(0,1,\ldots,7,0\) plus the shared edge \(04\), with ports \(1,3,5,7\) in cyclic order. Vertices \(2,6\) have degree two in the full graph. The result does **not** assume that an arbitrary pair of fused pentagons has only four ports.

**Exact certificate.** Write \(x_m=8\Pr(M=m)\) for exterior mask \(m\), with bits in port order. The unrestricted boundary polytope is \(x\ge0\), \(\sum_m x_m=8\), and \(\sum_{m\ni j}x_m=3\) for each bit \(j\). Enumerating all \(\binom{16}{5}=4368\) candidate bases by integer determinants gave **130 distinct vertices**: 71 integral, 52 of denominator two, and seven of denominator three.

The following five patch colorings cover those 130 vertices. Each tuple gives the eight vertex color sets as decimal bitmasks, in vertex order \(0,\ldots,7\). Each mask has three bits, and adjacent masks are disjoint.

| Patch coloring | Boundary vertices covered | Newly covered |
|---|---:|---:|
| `(7,88,164,67,56,131,84,168)` | 84 | 84 |
| `(7,200,52,67,56,196,35,152)` | 39 | 25 |
| `(7,88,38,193,56,131,28,224)` | 39 | 14 |
| `(7,200,22,193,56,194,13,208)` | 30 | 5 |
| `(7,200,52,67,56,131,52,200)` | 29 | 2 |

To reproduce the coverage test, let \(A_c\) be the mask of ports **not** using color \(c\). For each boundary vertex \(x\) and coloring, check all 168 upward-closed families \(U\) of four-bit masks:
\[
\sum_{m\in U}x_m\ \le\ \#\{c:A_c\in U\}.
\]
These are exactly the Hall inequalities for coupling the exterior mask \(M\) to a uniform color \(c\) with \(M\subseteq A_c\). The checks used integer arithmetic after clearing the denominator of \(x\). Convexity extends coverage from the 130 vertices to every boundary law. Sampling the patch conditionally on the actual exterior mask preserves the entire exterior distribution.

Consequently \(E_P\) is the whole admissible boundary polytope. Every valid smaller replacement has \(E_C\subseteq E_P\), so **no linear functional can have a strictly larger maximum on any such \(E_C\)**. This covers all 13,698 enumerated disk replacements with four cut edges and fewer than eight internal vertices before exterior-adjacency filtering. Exterior adjacencies only forbid masks; coincident attachments force bits to agree; missing edges can be handled by ignoring the corresponding port conflict. None invalidates the extension.

If two free port slots instead form an extra internal edge, the only triangle-free single-chord case up to symmetry is \(15\). With exterior color masks at ports \(3,7\) respectively equal to \((7,56)\) or \((7,7)\), exact patch extensions are `(88,35,196,56,7,152,100,131)` and `(28,35,196,56,67,140,19,224)`. These realize both endpoints of the two-bit overlap interval, hence all intermediate laws. Adding both possible chords gives a subdivision of \(K_{3,3}\), so is nonplanar.

This excludes the specified patch from a vertex-minimal counterexample to \(\chi_f(G)\le8/3\). It does not prove that conjecture or challenge the established unweighted bound.
