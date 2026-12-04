REPORT:

**No counterexample: every chain has \(\chi_f=8/3\), with or without caps.** The uncapped chains attain \(\alpha=3n/8\). Two caps raise \(\alpha\) by exactly \(2\) above that bound, regardless of chain length.

To rebuild the tile, replace opposite edges \(01,23\) of \(K_4\) by paths \(0-4-5-1\) and \(2-6-7-3\). Match port \((6,7)\) of each tile to \((4,5)\) of the next, in either order. A cap is the binary cube with edge \(000-001\) removed; match those endpoints to a free port. Each matching joins cofacial pairs in separate planar pieces and creates no triangle.

**Exact fractional certificate.** Choose uniformly from these eight tile sets, where \(234\) denotes \(\{2,3,4\}\):
\[
234,\quad235,\quad016,\quad146,\quad346,\quad017,\quad057,\quad257.
\]
Each is independent, and each vertex occurs three times. At either port, the counts for “empty, first occupied, second occupied” are \((2,3,3)\). Thus the next tile’s rows can be permuted so empty ports pair together and occupied endpoints never meet along a matching edge. At a cap, the six occupied-port rows force the two cube parity classes three times each; use each class once on the two empty-port rows. A single uniform row therefore includes every tile vertex with probability \(3/8\) and every cap vertex with probability \(1/2\). Conversely, enumerating all \(256\) tile subsets gives \(\alpha=3\), so any fractional coloring must satisfy \(8/q\le3\) on one tile.

**Exact weighted result.** For \(t\ge1\) tiles and \(h\in\{0,1,2\}\) caps, enumeration found that both maximal profiles \((2,1)\) and \((1,2)\) remain attainable even if either incoming port vertex is forbidden. Hence, for nonnegative branch, internal, and cap weights \(a,b,c\),
\[
M=t\max(2a+b,a+2b)+4hc,\qquad
W=4t(a+b)+8hc,\qquad
8M-3W=4t|a-b|+8hc.
\]
An integer dynamic program independently confirmed the formula for \(t=1,2,5,16\), zero or two caps, and every \(a,b,c\in\{0,1,2,3\}\). The fractional certificate rules out **arbitrary** vertex-weight witnesses on this family, not just these three-level weights. The general conjecture is not decided by this test.
