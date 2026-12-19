REPORT:

No counterexample. **Every admissible eight-face assignment at \(k=4\) is peelable.** In fact, the maximum \(\chi_f\) over those assignments is exactly \(38/17=9/4-1/68\). The unpeelable search is exhausted on the four-, six-, and eight-face bridgeless cubic plane cores; this does not settle the conjecture for larger cores.

Each entry below is the number of unpeelable length assignments, followed by their maximum \(\chi_f\). Counts distinguish edge-length vectors on a fixed core, not necessarily distinct expanded graphs. Zero lengths were included.

| Faces | Plane cores | \(g=5\) | \(g=7\) | \(g=9\) | \(g=11\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 0 | 0 | 0 | 0 |
| 6 | 14 | 77; \(11/4\) | 1; \(19/8\) | 0 | 0 |
| 8 | 291 | 35,668; \(14/5\) | 13,082; \(22/9\) | 311; \(30/13\) | 0 |

**Why the search is exhaustive:** With at most eight dual vertices, the only nontrivial odd-cut inequalities needed are the triple slacks \(g-L(E(T))\ge0\). A perfect matching consumes either zero or one unit of each edge coordinate and each triple slack. Choosing a matching in the minimal face containing \(L/g\) therefore permits one integral subtraction, and iteration decomposes \(L\) into \(g\) matchings. In an unpeelable decomposition, each summand must have a slack coordinate that it alone consumes; otherwise it can be removed twice. The summands are thus affinely independent, giving \(g\le 2f-5\). This also rules out all larger odd \(g\) beyond the table. For every surviving assignment, rational primal and dual branch-pattern LP solutions were checked by integer arithmetic.

**Why \(38/17\) is sharp:** Reversing a peel takes a coloring bound \(2+1/t\) to \(2+1/(t+1)\). The three eight-face residual maxima have \(t=5/4,9/4,13/4\), respectively; chains reaching \(g=3\) start with \(t\ge1/2\) by four-colorability. Thus every chain reaching \(g=11\) gives \(\chi_f\le 2+4/17\).

An attaining graph is obtained by replacing each listed pair by an internally disjoint path of the indicated length, in order:
```text
edges:   (0,1) (0,2) (0,3) (1,3) (1,2) (2,4) (3,5) (4,6) (4,7)
lengths:   9     1     1     1     1     3     1     1     1
edges:   (5,8) (5,9) (6,9) (6,10) (7,11) (7,8) (8,11) (9,10) (10,11)
lengths:   1     1     3      7      1      3      7      1       1
```
The expansion was checked directly: it is planar, has odd girth \(11\), and has \(38\) vertices. Maximal-independent-set enumeration gives \(\alpha=17\), and a \((38:17)\)-coloring was verified edge by edge. Its unit-weight margin is \(4\cdot38-9\cdot17=-1\), not positive.
