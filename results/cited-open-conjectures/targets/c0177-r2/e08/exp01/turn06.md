REPORT:

No counterexample. Across all **1,016,738 connected caps** obtained by cutting two vertex-disjoint edges of the 4,681 connected simple cubic bases through order 16, every port matching admitted a colouring. The sharp minimum was **20 of the 108 labelled core colourings surviving**, at base order 14. The hypothesis is ruled out through order 16; larger caps and the general question remain unresolved.

| Base order | Bases | Connected cuts | Minimum surviving core colourings |
|---:|---:|---:|---:|
| 4 | 1 | 3 | 44 |
| 6 | 2 | 36 | 42 |
| 8 | 5 | 209 | 58 |
| 10 | 19 | 1,410 | 40 |
| 12 | 85 | 9,859 | 40 |
| 14 | 509 | 84,825 | **20** |
| 16 | 4,060 | 920,396 | 40 |

Cuts are counted per base, not up to cap isomorphism. The core’s port symmetry reduces the 24 bijections to three representatives per cut: **3,050,214 matching tests**. For each colour of radius \(r\), the boundary test required \(p+1+q>r\) across each seam, where \(p,q\) are the nearest distances to that colour on the two sides, capped at \(r\). The test also rejected two core \(B\)-ports matched to adjacent cap ports. That rejection never triggers here: the core has diameter three, so it contains at most one \(B\). In the reverse direction, core ports are nonadjacent, so crossing twice cannot create a cap-to-cap conflict within distance three.

**Explicit minimizer.** On vertices 0–13, take the three cycles `(0,3,9,2,1,8)`, `(4,7,12)`, `(5,6,13)`, and add edges `(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)`. This is the cap; its cubic base is obtained by restoring `(1,3)` and `(8,9)`. For the core, delete `12,34` from \(KG(5,2)\), where disjoint digit pairs are adjacent. Number the remaining pairs `13,14,15,23,24,25,35,45` as vertices 14–21, respectively. Add seams `(20,1),(21,9),(16,3),(19,8)`.

An independent SAT enumeration using distances in the **intact** 22-vertex graph confirmed exactly 20 surviving core colourings; the other two matching representatives for this cut gave 80 and 84. One full colouring in vertex order 0–21 is `2131213000101000011122`. Its four class minimum distances are exactly **\(2,2,3,4\)**.

**Restoration control: zero of 108.** Restoring the original two vertices gives Petersen, with edge list grouped by first endpoint: `12:34,35,45; 13:24,25,45; 14:23,25,35; 15:23,24,34; 23:45; 24:35; 25:34`. Its diameter is two, so every eligible \(B\) is empty or a singleton, and every maximal eligible \(A\) disjoint from it is a singleton. Digit permutations reduce all 100 ordered cases to the following residual odd-cycle certificates:

| \(A\) | \(B\) | Residual pentagon, in cyclic order |
|---|---|---|
| `{12}` | empty | `13,25,14,23,45` |
| `{12}` | `{34}` (disjoint digit pairs) | `13,25,14,23,45` |
| `{12}` | `{13}` (intersecting digit pairs) | `14,23,15,24,35` |

Thus only the excluded Petersen control had zero survivors.
