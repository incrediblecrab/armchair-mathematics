REPORT:

**No counterexample occurs in the prescribed search.** For rows \(I=(0,\ldots,r-1)\) and every \(r\)-element column set \(J\subseteq\{0,\ldots,12\}\), \(1\le r\le6\), I computed all 4,095 determinants by exact integer polynomial arithmetic. This included 3,437 column sets with at least two internal gaps. All 86,859 coefficients inspected through the midpoint were **strictly positive**. Each determinant was palindromic, so the opposite half was positive as well.

For example, \(I=(0,1,2)\), \(J=(0,2,4)\) gives a degree-nine minor. Its coefficients of \(a^{9-k}b^k\) for \(k=0,\ldots,4\) are \(768,\ 12984,\ 81568,\ 257494,\ 448666\); the remaining five occur in reverse order.

The Littlewood–Richardson reduction therefore rules out a negative coefficient for every rank-\(r\) minor with **\(r\le6\) and \(\max I+\max J\le r+11\)**, even when both index lists have gaps: each minor is a nonnegative integer sum of tested minors. The gapped-column hypothesis is ruled out in this range. The evidence supports, but does not prove, the joint coefficientwise conjecture.
