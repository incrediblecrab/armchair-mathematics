REPORT:

**No counterexample exists in either specified family.** At order 16, every strongly 3-connected assignment has a dispensable matching arc or a dispensable heavy cycle arc. At order 18, at least four of the nine matching arcs are individually dispensable, and four is sharp. This rules out the proposed construction, not the general \(k=3\) analogue.

**Order 16.** I tested all \(\binom{16}{8}=12{,}870\) choices of matching tails, reduced to 257 orbits by cycle symmetries and arc reversal. For a chord to be critical, it must be the sole crossing in one direction between the two bidirected paths left by a nonadjacent vertex-pair deletion. There are 208 such oriented cuts. For each heavy cycle arc, direct enumeration gave 143 possible cuts with that arc as the sole cycle crossing and neither shore a singleton.

All 257 instances were **UNSAT** even without requiring any permutation arc to be critical or requiring a permutation cycle longer than two. Requiring connectivity and witnesses for just the matching arcs and heavy cycle arcs already sufficed. A separate unit-propagation checker verified 151,671 proof additions; aggregate proof digest: `a959ca603b5d533b3d4541c19df460771c1fa31a97cfcf35c49a7bc40010c945`.

**Order 18.** All eight block-sign vectors leave the same 24 of 270 oriented interval cuts without a permutation crossing. Only those 24 can witness a matching arc. Per sign vector, exact enumeration covered 684,785,664 labeled oriented matchings, of which 416,461,824 gave strong 3-connectivity. The maximum number of critical matching arcs was **five**, attained by 663,552 matchings; none had six through nine.

For a reproducible sharp example, use the bidirected cycle on \(0,\ldots,17\), the \(+2\bmod 6\) permutation within each of the three consecutive blocks, and the matching
\[
13\to0,\quad 7\to1,\quad 2\to11,\quad 3\to14,\quad 17\to4,\quad
5\to8,\quad 12\to6,\quad 9\to15,\quad 10\to16.
\]
Direct reachability replay passed all 172 deletions of zero, one, or two vertices. Nine vertices have \((d^-,d^+)=(3,4)\), and nine have \((4,3)\). But deleting any one of \(7\to1,\ 3\to14,\ 9\to15,\ 10\to16\) preserves strong 3-connectivity. Exactly 5 matching, 12 permutation, and 24 cycle arcs are critical: **41 of 63**, so the graph is not minimal.
