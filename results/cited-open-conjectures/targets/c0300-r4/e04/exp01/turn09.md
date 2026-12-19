REPORT: No counterexample exists through 24 vertices. If a triangle-free subcubic planar graph has \(\chi_f(G)>8/3\), it has at least 25 vertices. This rules out the proposed small-counterexample hypothesis, not a counterexample at larger order.

**Last fully exhausted order: 24 for possible smallest counterexamples; 20 for the unpruned kernel-expansion LP census.** At order 20, all 9,912,321 non-tight expansions were certified, and 11,797 attained \(8/3\). At orders 21–24, the search used reductions rather than computing the exact optimum of every isomorphism class:

| Order | Remaining candidates certified | Independence-tight | Largest non-tight \(\chi_f\) among candidates |
|---:|---:|---:|---:|
| 21 | 133,191 | 0 | \(21/8\) |
| 22 | 391,935 | 0 | \(21/8\) |
| 23 | 1,156,401 | 0 | \(13/5\) |
| 24 | 3,447,172 | 5 | \(21/8\) |

All five tight candidates at order 24 had \(\chi_f=8/3\). The certificates did not rely on floating-point comparisons: integer multiplicities of independent sets gave total multiplicity \(T\) and minimum vertex coverage \(H\), with \(8H\ge3T\). Sampling by multiplicity therefore meets the paper’s \(3/8\) marginal demand. Exact matching lower bounds came from vertex weights or an embedded odd cycle.

**Why the reduced census suffices.** Choose a counterexample with fewest vertices, then most edges. In addition to the cut-vertex and long-path reductions, a two-edge cut in its cubic kernel is impossible. Complete each shore by a three-edge path between its terminals; both completed graphs are smaller. In an 8-unit palette, the two terminal 3-sets on either shore intersect in at most 2, because the two disjoint internal 3-sets both avoid that intersection. For intersection \(p\), the four terminal-membership classes have measures \((2+p,3-p,3-p,p)\). All 16 Hall inequalities for pairing disjoint masks passed exactly at each of the four corners \((p,q)\in\{0,2\}^2\); by affinity they hold throughout \([0,2]^2\). Thus the shore colorings glue. Apart from the small theta kernel, this leaves 3-connected cubic kernels, enumerated via their dual triangulations. Expansions were also excluded when they mapped to a smaller qualifying graph, or when two cofacial degree-two vertices could be joined without creating a triangle, contradicting edge maximality.

**A reproducible non-tight equality case.** On vertices \(0,\ldots,9\), take edges `01 02 06 13 17 24 25 34 35 48 59 67 89`. Exhaustive subset enumeration gives \(\alpha=4>30/8\). Give weight 1 to every vertex except 6 and 7, which receive 0. The total is \(W=8\) and the maximum independent-set weight is \(M=3\): **\(8M=3W=24\)**, not the strict inequality needed for a counterexample. The eight independent-set masks `189 b1 b1 146 252 162 28c 28c` (hexadecimal, bit \(v\) denotes vertex \(v\)) cover every vertex three times except vertex 7, covered five times. Together these certificates give \(\chi_f=8/3\) exactly.
