REPORT:

No counterexample occurs for the specified \(J\) in \(D_5\) or \(D_6\). In all **779** intervals with a zero-defect bottom and a positive witness, at least one positive upward image failed \(J\)-maximality, but a different literal reflection image retained every descent in \(C=D_R(x)\cap D_R(w)\). In every case such a detector was a **Bruhat cover**. This rules out the proposed obstruction for these endpoint pairs and every admissible parabolic subset of \(C\), not in general.

| Type | Maximal tops | Comparable pairs | Zero bottoms | Zero bottoms with positive witness | Exactly one positive \(C\)-neighbor |
|---|---:|---:|---:|---:|---:|
| \(D_5\) | 240 | 16,596 | 9,745 | 40 | 31 |
| \(D_6\) | 1,440 | 497,840 | 193,712 | 739 | 495 |

The fork obstruction itself was real: an image losing only \(r\) **among the fork descents** and another losing only \(s_1\) occurred in the same interval for 40 of 40 cases in \(D_5\) and 631 of 739 in \(D_6\). Counts below are positive upward image incidences, before filtering on any other descent.

| Type and position swap | Neither fork descent lost | Only \(r\) lost | Only \(s_1\) lost | Both lost |
|---|---:|---:|---:|---:|
| \(D_5\), ordinary | 0 | 80 | 0 | 80 |
| \(D_5\), negated | 80 | 0 | 80 | 0 |
| \(D_6\), ordinary | 612 | 1,264 | 0 | 1,264 |
| \(D_6\), negated | 1,876 | 0 | 1,264 | 0 |

**Exact \(D_6\) near miss.** Take \(C=\{r,s_1,s_2,s_3,s_5\}\). Here \(x<z\le w\), and the complete literal \(C\)-maximal upward neighbor list of \(x\) below \(w\) consists of the single row \(y\):

| Vertex | Signed window | Length | \(d_w\) | \(q_w\) |
|---|---|---:|---:|---:|
| \(x\) | \((-1,-2,-3,-4,6,5)\) | 13 | 29 | 0 |
| \(w\) | \((-1,-2,-3,-5,-4,-6)\) | 29 | 29 | 0 |
| \(z\), nonneighbor witness | \((-1,-2,-3,-6,5,4)\) | 15 | 30 | 1 |
| \(y\), negated swap of positions 4 and 6 | \((-1,-2,-3,-5,6,4)\) | 14 | 30 | 1 |

All **16** upward reflection images of this \(x\) in \(I_w\) had positive defect; the other 15 failed \(C\)-maximality. The computation formed \(I_w\) by subwords of a reduced type-\(D\) word and counted both signed swaps for every position pair, including long edges and no single-coordinate flips. Maximal lifts were used for degree lookup only; descent tests used the literal images.
