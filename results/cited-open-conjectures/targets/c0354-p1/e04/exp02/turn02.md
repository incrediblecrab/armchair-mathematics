REPORT:
**No counterexample.** At \((35,2,16)\), the best profile with a label pivotal to both votes contains **26,004,320** sets. Its signed gap from the all-split product benchmark \(B=30,066,346\) is **\(-4,062,026\)**. This rules out the specified five-label weighted-vote construction, not the conjecture more generally.

The exact search covered all \(31\cdot126^2=492,156\) profiles, using attainable subset sums for the quotas and summing the joint count over all 32 label masks. Of these profiles, 257,739 had a label pivotal to both votes; none tied or beat \(B\). All 761 ties had disjoint pivotal supports. Indivisible weights did change which sets a vote accepted in 2,983 genuinely shared profiles, but never improved the best joint count. The benchmark was attained at split sizes \(2+33\) and \(3+32\).

**Best profile and certificate.** Take \(x=0\): all 30 bulk coordinates have weights \((0,4)\), and the five label pairs are \((1,1),(1,1),(1,1),(1,1),(0,1)\). The included and omitted quotas are \(3\) and \(93\), respectively. Thus a set must include at least three of the first four labels. For each of the nine qualifying masks other than the full mask, it may include at most seven bulk coordinates; for the full mask, at most six. The other 22 masks contribute zero. This gives
\[
9\sum_{j=0}^{7}\binom{30}{j}+\sum_{j=0}^{6}\binom{30}{j}
=9(2,804,012)+768,212=26,004,320.
\]
Every pair shares at least two of the first four labels and omits at least \(30-2\cdot7=16\) bulk coordinates. Both bounds are sharp simultaneously: take label masks \(\{1,2,3,5\}\) and \(\{1,2,4\}\) with disjoint seven-element bulk parts.
