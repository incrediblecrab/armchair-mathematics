REPORT:

**The \(B_6\) hypothesis is ruled out.** Every admissible doubled-path labeling of the hexagonal bipyramid, including zero labels, admits a \((4k+2:2k)\)-coloring. Its fractional chromatic number is therefore at most \((2k+1)/k\) for every \(k\ge1\). This excludes the entire proposed family, not counterexamples on other planar graphs.

**Exact finite computation.** Cut the rim at two opposite vertices \(a,b\). Each half has rim path \(a-x-y-b\) and shares the ordered separator consisting of the two poles and \(a,b\). For each half-labeling, the computation recorded which separator colorings, up to color permutation, extend to \(x,y\). It then checked that every compatible pair of inclusion-minimal palettes intersects. A common orbit lets the two colorings glue.

| \(k\) | Separator coloring orbits | Ordered augmented labelings | Minimal palette pairs checked | Smallest intersection |
|---:|---:|---:|---:|---:|
| 1 | 14 | 938,902 | 206 | 1 |
| 2 | 107 | 108,940,900 | 6,477 | 1 |
| 3 | 577 | 5,266,003,709 | 150,009 | 1 |

These are integer checks of actual \((2k+1:k)\)-colorings, not LP tolerances. The counts include multiplicity from auxiliary labels on the pole pair and on \(ab\); neither auxiliary label constrains colors. This loses no original labeling: if \(E,O\) are the shortest even and odd walk lengths between a missing pair, then \(E+O\ge N:=2k+3\). One can therefore choose an even length \(2d\in[0,N-1]\) with \(N-O\le2d\le E\), adding the pair without shortening odd girth. The joint Farkas MILPs timed out; their bounds are not used.

**Why the finite checks settle all \(k\).** Put \(y_e=2d_e\). By the cut-polytope characterization for \(K_5\)-minor-free graphs, admissibility represents \(y\) as a sum of cuts with nonnegative masses totaling \(N\). For \(B_6\), these can be replaced by **exactly \(N\) unit cuts**:

- For an odd edge pattern \(F\) on a chordless cycle \(C\), put \(D_F=\sum_{e\in F}(N-y_e)+\sum_{e\in C\setminus F}y_e\). The slack \((D_F-N)/2\) is a nonnegative integer because cycle sums of \(y\) are even. Extracting a cut at Hamming distance \(h\) from \(F\) consumes \((h-1)/2\) slack and preserves cycle parity. No supported cut consumes slack at a tight inequality.
- The chordless cycles are exactly 12 triangles, nine quadrangles, and one hexagon. Extraction costs at most one on the first two types and two on the hexagon. Thus only a slack-one hexagon pattern can block a supported cut. For each such pattern the blocked mass is at most \(1/2\), since the mass-weighted extraction cost equals its slack. Two slack-one patterns differ in at most two positions when \(N\ge4\): their Hamming distance times \(N\) is at most \(2N+4\), and their distance is even. Exact enumeration gave maximum clique size **6** among odd six-bit patterns at mutual distance at most two. Hence at most **3** mass is blocked. For \(N\ge4\) a supported cut can be extracted, preserving the edge bounds and all cycle inequalities.
- At \(N=3\), the odd coordinates form a cut by cycle parity. Switching that cut makes every coordinate 0 or 2. Contract the zero edges; the computation checked all **1,836** connected contraction partitions of \(B_6\). Each quotient is 4-colorable, so words \(000,011,101,110\) realize the remaining edges at distance two. Undoing the switch gives the last three unit cuts.

Normalize the \(N\) cuts to exclude one fixed vertex, making them seven-bit vectors. Their XOR is zero because every edge is crossed \(2d_e\) times and \(B_6\) is connected. A smallest odd zero-XOR sublist has size \(m\in\{1,3,5,7\}\): it has no proper dependency, since a proper odd dependency could be kept and a proper even one deleted. Thus \(m\le 7+1\), and \(m\) is odd.

For \(m=5,7\), the retained cuts give even crossing counts and an admissible smaller labeling at \(k'=1,2\), respectively. Double an integral coloring from the corresponding table row. For each remaining cut add two fresh colors, one on each shore. Each endpoint gains one color per cut, and its difference from another endpoint increases by one exactly when that cut separates them. For \(m=3\), discard the three cuts; for \(m=1\), discard the zero cut and any two others. In either case no edge loses more than two crossings. Use the same shore colors on the remaining cuts and add two unused colors.

In every case this gives \(2k\) colors per endpoint from \(4k+2\), with endpoint difference \(j=|A\setminus B|\) satisfying \(2d_e-2\le j\le2d_e\). **This certifies the paths, not just the branch vertices:** two disjointness steps can exchange any two colors, so the even path of length \(2d_e\) extends exactly when \(j\le2d_e\). For the odd path, the closest set disjoint from \(B\) differs from \(A\) in \(2k-j\) colors; reaching it before the last step requires exactly \(j\ge2d_e-2\). The paths have disjoint interiors, so their extensions give the claimed coloring of the whole graph.
