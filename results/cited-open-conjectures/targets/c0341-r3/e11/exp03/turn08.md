REPORT: No counterexample. At \(k=3\), the largest exact \(\chi_f\) was \(30/13\) for two disks and \(37/16\) for three lens attachments. Even the latter is \(1/48\) below \(7/3\). This seam construction is ruled out; the computation does not settle the conjecture.

| Exact \(\chi_f\) | Disk pairs (unordered sides, labeled twist) | Three lenses (labeled face, sides and twists) |
|---|---:|---:|
| \(9/4\) | 18 | 0 |
| \(23/10\) | 30 | 841,424 |
| \(30/13\) | 6 | 78,736 |
| \(37/16\) | 0 | 12,960 |

**Why the seams cannot obstruct \(7/3\).** Both disk sides admit the same dihedrally invariant rim law: mass \(1/4\) on the empty trace, \(3/4\) on each of the nine size-four traces, and zero elsewhere. Its total is 7, each vertex marginal is 3, and its deficit is exactly 1. For lens attachments, every side and twist realizes the entire endpoint-overlap interval: \([2,3],[1,2],[0,1],\{0\}\) for labels \(1,2,3,4\), respectively. One rational host table therefore works even with **all 30 lenses filled simultaneously**. The spectrum above used unrestricted trace laws and rationally checked primal and dual optima. Coupling did matter below target: 256 configurations required all three attachments to exceed \(23/10\).

**Rebuildable extremizer.** In the question’s zero-based edge indexing, fill host edges \((5,7,10)\) with three large disks. Number each rim cyclically \(0,\ldots,8\), placing disk terminals \((0,8,9,7,11)\) at positions \((0,1,4,5,6)\). For each host edge \(u<v\) of label \(p\), identify \(u,v\) with rim positions \(i,i+\min(2p,9-2p)\pmod 9\), using offsets \((6,0,0)\), respectively. Omit disk edges 2 and 23 and keep only the odd branches on the pentagon. The resulting graph is planar, with 726 vertices, 891 edges and odd girth 9.

For an exact lower certificate, give unit weight to the following vertices, zero elsewhere; \(e:L\) denotes **all interiors** of the length-\(L\) branch of edge \(e\).

- **Host:** terminals \(\{1,2,4,6,7,8,9,10,11\}\); branches \(19:3,26:2,27:2,29:5\).
- **Disk on host edge 5:** terminals \(\{1,2,10\}\); rim positions \(\{0,1,4,5\}\); branches \(8:7,12:2,25:7\).

Conditional rim pricing and a separate independent-set recursion on the 37 positive-weight vertices both gave \(A=16\). Thus \(W/A=37/16\), matching the coloring upper bound exactly, but \(3W-7A=111-112=-1\).
