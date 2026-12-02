REPORT:

**No counterexample exists in the six tested slices.** Of 28,458 labelled matchings, 96 passed the unoriented cut test. Their 27,648 orientations included 19,076 strongly 3-connected digraphs, but none was arc-minimal.

| Host | Uncovered vertices | Matchings | Cut-pass matchings | Orientations tested | Strongly 3-connected | Min. removable heavy arcs |
|---|---:|---:|---:|---:|---:|---:|
| \(C_4\square C_4\) | 0 | 272 | 4 | 1,024 | 728 | 15 |
| \(C_4\square C_4\) | 2 | 3,712 | 32 | 4,096 | 3,584 | 18 |
| \(C_3\square C_6\) | 0 | 224 | 2 | 1,024 | 112 | **9** |
| \(C_3\square C_6\) | 2 | 6,228 | 36 | 9,216 | 2,988 | 14 |
| \(C_4\square C_5\) | 0 | 722 | 2 | 2,048 | 1,824 | 17 |
| \(C_4\square C_5\) | 2 | 17,300 | 20 | 10,240 | 9,840 | 20 |

The minima are attained **among cut-pass matchings**. A rejected matching cannot give a counterexample: some matched pair stays connected in the bidirected backbone after every deletion of at most two other vertices, so its retained arc is removable in every strongly 3-connected orientation. For the survivors, the computation tested every orientation and every arc, including heavy arcs outside the matching. A direct reachability check verified each reported minimum on an attaining digraph.

The closest survivor is the triangular-prism construction on \(\mathbb Z_3\times\mathbb Z_6\): for odd \(j\), retain only \((x,j)\to(x,j+1)\) on that boundary; keep every other edge bidirected. All 172 vertex-deletion sets pass. Of its 18 heavy arcs, the nine one-way boundary arcs are critical: deleting the other two tails on the same boundary makes the chosen arc its prism’s sole exit. The nine arcs \((x,j)\to(x,j-1)\) for odd \(j\) are removable: each has three internally vertex-disjoint bypasses, one through each other row of its prism and one going forward around row \(x\).

Leaving two vertices uncovered increased the survivor minimum on every host. The hypothesis is therefore ruled out for the specified matchings, not for other matching sizes or for \(k=3\) in general.
