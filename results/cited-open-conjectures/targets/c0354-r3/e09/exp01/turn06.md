REPORT:

**No counterexample exists at slack \(H=11\).** For every positive \(p,q\) and \(n=p+q+11\), the unrestricted maximum cardinality is exactly
\[
2^n w(n,p,q)=P=2\max_{0\le i\le5}S(p+2i,i)\,S(q+10-2i,5-i).
\]
A maximizing family is explicit: for a maximizing \(i\), allow at most \(i\) omissions in the first \(p+2i\) coordinates and at most \(5-i\) inclusions in the last \(q+10-2i\), leaving one coordinate free. Two members share at least \(p\) coordinates in the first block and omit at least \(q\) common coordinates in the last.

**Boundary cases.** The adjacent-boundary argument handles families containing two distinct boundary profiles. With at most one, the tail bound excludes \(M=\max(p,q)\ge2000\): the interior weight is strictly below \(P/2\), and a single boundary profile weighs at most \(P/2\). Below the cutoff, 10,385 of 1,999,000 unordered parameter pairs passed the weight filter. All 67,064 surviving oriented single-pin cases had exact \(U_i\le P\); none required branching.

**No-boundary cases.** The prefix criterion gave 6,344 self-compatible interior profiles, reducing to 4,497 classes with distinct conflict neighborhoods. Of the 2,805 parameter pairs left after elementary bounds and equation (1.1), conflict-clique partitions certified 2,722 and integer weighted clique covers certified another 81. Exact branching closed the last two: \((p,q)=(2,2)\) with upper bound **4,092** in 12 search nodes, and \((3,3)\) with upper bound **7,540** in 4 nodes. The products attain those bounds: \(2\cdot22\cdot93=4,092\) and \(2\cdot29\cdot130=7,540\).

This establishes the \(H=11\) hypothesis, not the conjecture for arbitrary slack.
