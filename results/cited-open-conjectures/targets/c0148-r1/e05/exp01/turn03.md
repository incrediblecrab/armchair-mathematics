REPORT:

**No counterexample occurs for \(|\mu|\le 12\), for any negative integer \(k\).** The intermediate-\(m\) hypothesis is ruled out in this range. Wilson’s conjecture remains unresolved for larger partitions.

For the 165 previously uncertified shapes, I reconstructed the integer Schur coefficient arrays of \(J_\mu\) from (2.3)–(2.4). Setting \(m=-k\), I tested all **1,834** pairs \((\mu,m)\) with \(4\le m\le D\). Every division by \((q-1)^{|\mu|}\) was exact. The resulting 70,081 nonzero Schur polynomials contained **16,893,941 positive scalar coefficients and none negative**.

The tail test also passed for **all 165 shapes**. Writing \(d=hm+s\), every fixed-\(s<D\) forward difference and every mixed forward difference for \(s=D+i,\ m=D+i+j+1\) was nonnegative. These are the binomial-basis coefficients of polynomials of total degree at most \(|\mu|-1\), so the check covers every \(m>D\), not just the sampled values. Exact division at \(m=D+1,\ldots,D+|\mu|\) also certifies divisibility throughout the tail: the numerator’s order-\(r\) derivative at \(q=1\) is polynomial in \(m\) of degree at most \(r\), and vanishes at all those points for \(r<|\mu|\).

For the priority shape \(\mu=(3,3,2,1)\), all 11 Schur shapes in its dominance ideal occurred at each of \(m=4,5,6,7\), with respectively **743, 952, 1,161, and 1,370** positive scalar coefficients. For \(m\ge8\), exactly **12,389 of 13,860** fixed-residue differences and **8,561 of 9,900** mixed differences were positive; every other difference was zero.

The size-12 conclusion combines these computations with the logged \(m=1,2,3\) sweep, the three prior all-\(m\) certificates, and the paper’s hook and two-column results.
