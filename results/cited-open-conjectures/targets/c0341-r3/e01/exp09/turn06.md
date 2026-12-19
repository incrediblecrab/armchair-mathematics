REPORT:

**No counterexample found.** The strongest patched bipyramid had odd girth \(7\) and exact fractional chromatic number \(17/7\), below \(5/2\) by \(1/14\). More decisively, every periodic word built from the tested one- and two-hub disk family admits a \((5:2)\)-coloring, for every repeat count giving at least three sectors. That family is ruled out, not just the individual graphs priced by LP.

The family-wide certificate was boundary extension. Across 324,192 eligible labelled disk templates—one hub on a heptagon, or two hubs on complementary closed boundary arcs with an optional connecting path—**all 14 boundary-coloring orbits** in \(KG(5,2)\) extended. Paths of length at least four impose no endpoint constraint in this target. Give both poles the same 2-set and all rim junctions the same disjoint 2-set. On every five-edge rim path, use the same closed five-step Petersen walk from the junction color. Both disks then extend the **same six rim colors**, so the coloring closes for an arbitrary word.

**Rebuildable strongest example.** Use three cyclic rim junctions, join consecutive junctions by paths of length five, and join both poles to every junction by unit edges. Patch all six heptagonal faces identically. Label each face \(0\) at its pole and \(1,\ldots,6\) along its rim path in a common rim direction. Add private hubs \(7,8\) and the following internally disjoint paths, listed as `(end, end, length)`:
```
(0,7,1) (6,7,5) (5,7,1) (4,7,2) (4,8,3)
(3,8,3) (2,8,3) (1,8,2) (0,8,1) (7,8,2)
```
The graph is planar by the face construction. Its odd girth is exactly seven: the original heptagons remain, and each disk excursion is at least as long as a boundary walk of matching parity.

For the exact weight certificate, give one pole \(y\) weight 3, every junction weight 2, and the four internal vertices of each rim path weight 1. In each disk on the \(y\)-side, give weight 1 to both hubs and to every internal vertex of paths \(6\!-\!7,\ 4\!-\!8,\ 3\!-\!8\). All other weights are zero. This gives \(W=51\). With \(y\) excluded, the exact sector maximum for junction bits \(a,b\) is \(7+a-b\), charging only the incoming junction; the differences telescope around the rim. With \(y\) included, both bits are zero and each sector contributes 6. Thus \(A=\max(21,3+3\cdot6)=21\), so **\(2W-5A=-3\)**. Exactly checked rational coloring masses gave the matching upper bound \(W/A=17/7\).

The plain-page search also found no obstruction: at \(k=2\), all 131,063 eligible reduced length vectors on three junctions and all 7,072,305 on four mapped to \(C_5\). At \(k=3\) on three junctions, 613 of 5,195,936 eligible vectors failed to map to \(C_7\), but all 613 admitted a \((7:3)\)-coloring. At \(k=2\), patching raised the measured optimum from \(7/3\) to \(12/5\) and then \(17/7\), without crossing the conjectured bound. For larger disks, 476 skeleton–boundary-orbit searches proved extension and 126 timed out. Those cases and the general conjecture remain unresolved.
