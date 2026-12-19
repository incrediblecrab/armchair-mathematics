REPORT:

**No counterexample exists on either capped host under the required heavy-port restriction.** Among strongly 3-connected spanning subdigraphs with no \((3,3)\) vertex and a singleton heavy entrance or exit at every cap, the exact minimum number of removable arcs is **10** on 12 vertices and **14** on 15 vertices. The bounds of 9 and 13 were UNSAT; the following examples attain 10 and 14.

| Vertices | Vertex-deletion tests passed | Critical / selected arcs | Heavy arcs certified directly at ports | Other certified heavy arcs |
|---:|---:|---:|---:|---:|
| 12 | 79/79 | 32/42 | 2 | 4 |
| 15 | 121/121 | 39/53 | 4 | 2 |

**The obstruction is inside each cap.** Write \(f_0,f_1,f_2\) for its face and \(x_i\) for the interior vertex opposite \(f_i\). A heavy interior arc \(x_i\to x_j\) is always removable: its tail sends to all four host neighbors and its head receives from all four. For the third index \(k\), two replacement paths go through \(x_k\) and \(f_k\), respectively. A third goes from \(x_i\) to \(f_j\), through the exterior to \(f_i\) avoiding \(f_k\), then to \(x_j\). That exterior path exists because, with only \(f_j\) surviving on the face, \(f_j\) can reach an exterior vertex \(w\) without entering the cap; with only \(f_i\) surviving, \(w\) can reach \(f_i\) outside the cap. The three replacements have disjoint interiors, so deleting two vertices cannot block them all.

The local enumeration shows why this matters: of the 102 labeled cap assignments passing the interior degree tests, the three single-surviving-port connectivity tests, and having a singleton port arc heavy at its interior end, **66 had two heavy interior arcs, 24 had three, and 12 had four**. None had fewer than two.

The attaining digraphs have these out-neighborhood masks, with bit \(v\) in row \(u\) denoting \(u\to v\), numbered from zero:

- **12:** `(3204,28,290,2578,194,523,404,336,197,3104,2593,1544)`
- **15:** `(3328,24584,4208,563,194,9728,400,337,197,3080,2592,1545,24612,20482,12294)`

These examples do certify heavy arcs beyond the ports. In the 12-vertex example, deleting \(\{0,1\}\) makes the central arc \(3\to4\) the sole exit from \(\{3,5,9,10,11\}\). But the interior arc \(6\to7\) has replacement paths \(6,8,7\), \(6,4,7\), and \(6,2,5,0,7\). Thus the port mechanism works, but cannot yield minimality in this search. The result does not settle the general \(k=3\) question or challenge the quoted \(k=2\) theorem.
