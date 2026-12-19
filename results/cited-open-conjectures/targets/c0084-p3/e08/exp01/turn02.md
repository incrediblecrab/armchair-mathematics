REPORT:

No counterexample. Across all **1,702** tops in \(D_6\) with \(D_R(w)=K=S\setminus\{i,4\}\), \(i\in\{2,3\}\), exactly **662** pairs had zero defect at \(x\) and positive defect somewhere in \([x,w]\). **Every one had a positive eligible cover**; none needed a noncover. The second bound does not produce the proposed failure.

| \(i\) | Tops | Comparable maximal pairs | Zero starts | Zero starts with a positive witness | Exactly one eligible detector | No simple-left detector |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 1,141 | 352,256 | 121,826 | 595 | 460 | 207 |
| 3 | 561 | 114,299 | 43,016 | 67 | 6 | 9 |

The prioritized fiber had 8 witnessed zero starts at \(w_0s_4s_2\), 12 at \(w_0s_4s_1s_2\), and no qualifying top for \(i=3\). For each top, I enumerated \([e,w]\) by reduced subwords and counted all 30 left reflections. The witness search included non-neighbors: any positive \(z\in[x,w]\) projects to a maximal representative \(\pi(z)\in[x,w]\) of the same degree, since \([e,w]\) is right-\(W_K\)-stable.

**Closest miss:** for \(K=\{1,3,5,6\}\), take signed windows
\[
w=(-2,-3,-1,-5,-4,-6),\quad x=(3,2,-1,-4,-5,-6),\quad z=(3,5,-1,-4,-2,-6).
\]
Here \(x\lessdot z\le w\) and \(d_w(x)=\ell(w)=27<d_w(z)=28\). Seven of eight positive upward neighbors were ineligible. The **complete** eligible upward list from \(x\) was:

| Left reflection root | Neighbor | \(d_w\) |
|---|---|---:|
| \(e_3-e_4\) | \((4,2,-1,-3,-5,-6)\) | 27 |
| \(e_3+e_4\) | \((-4,2,-1,3,-5,-6)\) | 27 |
| \(e_3-e_5\) | \((5,2,-1,-4,-3,-6)\) | 28 |

The nonsimple reflection \(s_{e_3-e_5}\) gives the surviving cover. This settles the two specified exact-descent families in favor of the assertion, not the general conjecture.
