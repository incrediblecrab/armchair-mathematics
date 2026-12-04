REPORT:

**Every rank-seven hive vertex of exact denominator four with integral boundary forces at least four integral hives with that boundary.** The exhaustive computation had no unresolved cases and imposed no boundary-size cutoff. This rules out the proposed source of counterexamples to KTT; it does not prove KTT for other denominators or ranks.

Of 5,727 nonzero parity-mask orbits, 1,572 survived the rank and six-slack balance tests. These yielded 25,230,304 denominator-four lift orbits to examine. Of those, 808,031 passed the initial rank test and 2,058 survived balance branching. Both signs were checked separately: **all 4,116 signed checks closed**.

The final trees had 37,592 leaves: 2,790 had deficient rank directly, 18,172 had no rank-15 tight set compatible with the six-slack balances, and 16,630 supplied four distinct integral corrections. The rank test modulo 65,521 is exact because every relevant determinant has absolute value at most \(2^{15}\). At each four-correction leaf, writing \(r=H\bmod4\), the witnesses satisfy \(4Rx\ge Rr-\ell\). Since \(\ell\) is a lower bound on the actual slacks, the four points \((H-r)/4+x\) are integral hives for **every** lift at that leaf. The leaf records are reproducible from turn 6; their SHA-256 is `62fbcd9751f3f1440a4820f472ae7a461d82e2b2c3b2aba16976a6943e586775`.

**Explicit nonvacuous example.** Take
\[
(\lambda,\mu,\nu)=((5,4,3,3,2),(4,4,3,2,1,1),(8,7,5,4,3,3,2)).
\]
Starting at height zero, use \(\lambda,\mu,\nu\) as boundary increments along \((0,0)\to(7,0)\), \((7,0)\to(0,7)\), and \((0,0)\to(0,7)\), respectively. In lexicographic interior-coordinate order, four times the vertex is
\[
(51,73,93,108,120,\;64,86,104,116,\;76,94,110,\;84,100,\;84).
\]
All rhombus slacks are nonnegative. Ordering rhombi by their lexicographically sorted obtuse-endpoint pairs, the zero-based tight rows \(4,8,11,13,16,24,27,30,34,42,45,51,54,56,58\) have interior determinant \(-8\). Thus this is a vertex, and \(51/4\) certifies its exact denominator. Independent exhaustive counts gave **23 integral base hives and 23 Littlewood–Richardson tableaux**, not three.
