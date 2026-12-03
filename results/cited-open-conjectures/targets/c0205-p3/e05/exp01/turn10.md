REPORT:

**No counterexample.** The exact search excludes every qualifying rooted chamber \(H\) with **11 or 12 nonroot vertices**, for all four overlaps of the root’s in- and out-neighborhoods. No qualifying chamber was found with 13–15 nonroot vertices, but those searches were not exhaustive.

For the exclusion, let \(b=|V(H)|-1\), \(d=|A(H)|-3|V(H)|\), \(p\) count vertices slack in both directions, and \(q\) count internal arcs from a tight tail to a tight head. The paper’s heavy-arc forest bound applied to the splice gives \(d+2p+3+q\le b\): two heavy seam endpoints in one internal forest component would form a cycle with its reversed copy. Degree counting gives \(2d\ge b+p\). For \(p\le1\), connectivity also requires \(q\ge2-p\), since deleting the root, the doubly slack vertices, and the crossing tails would otherwise separate the two banks. These bounds force \(p=0\) at both orders. The only possible \((d,q)\) are \((6,2)\) at \(b=11\), and \((6,2),(6,3),(7,2)\) at \(b=12\). Every remaining sole-crossing SAT case for these profiles returned UNSAT.

**Closest verified chamber:** root \(0\), with outgoing row masks
`[7168,1052,2090,4166,98,84,56,785,673,449,6272,5376,3584]`
(bit \(j\) denotes an arc to \(j\)). It passed all **92** intact deletion checks. Six of its nine heavy arcs had root-avoiding blockers; exactly \(1\to4,\ 2\to5,\ 3\to6\) did not.

Its splice has 24 vertices, twelve of each degree pair \((3,4)\) and \((4,3)\), and passed all **301** intact deletion checks. But only **78 of 84 arcs** were critical. Numbering original vertex \(i\) as \(i-1\) and its copy as \(i+11\), the removable arcs were \(0\to3,\ 1\to4,\ 2\to5,\ 15\to12,\ 16\to13,\ 17\to14\). For example, after deleting \(0\to3\), three internally vertex-disjoint bypasses remain: \(0\to1\to4\to3\), \(0\to2\to5\to3\), and \(0\to9\to6\to3\). No two deleted vertices avoiding the endpoints can block all three.

The splice therefore achieved connectivity and eliminated every \((3,3)\) vertex; **minimality** was the obstruction. The evidence rules out the two smallest proposed chamber sizes, not the construction at larger orders or the general \(k=3\) conclusion.
