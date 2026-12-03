REPORT:

**The doubled-sequence hypothesis is ruled out.** For every indexed \(14\)-tuple \(U\) in \(C_3^7\) and every singleton \(w\), the length-\(29\) sequence \(U\cdot U\cdot w\) has \(N_{15}>0\). This includes repeated points in \(U\). Since \(D(C_3^7)=15\), the result supports the conjecture at \(k=5\) for this family, but does not settle it for unrestricted sequences.

The exhaustive test normalized the required missing difference \(t=-\sum U-w\) to \(e_7\) and wrote \(U_i=(u_i,x_i)\). The projected relation space
\[
C=\{c\in\mathbb F_3^{14}:\ \textstyle\sum_i c_i=0,\ \sum_i c_i u_i=0\}
\]
has dimension at least seven. For \(c\in C\), let \(p,m\) count its entries \(1,2\), respectively, and let \(f(c)=\sum_i c_i x_i\). Avoidance requires both:
- If \(p=m\), then \(f(c)=0\): pad the positive and negative supports with the same indices to obtain two seven-subsets. A nonzero tag difference gives \(t\) in one of the two orders, producing a witness using \(w\).
- If \(p+2m=15\) or \(2p+m=15\), then \(f(c)\ne0\): otherwise the residues of \(c\) or \(-c\) are multiplicities selecting a zero-sum of length \(15\) from \(U\cdot U\) alone.

These conditions must hold on **every seven-dimensional subspace** of \(C\), so projections of smaller affine rank are covered too. After permuting indices, any such subspace has a generator matrix \((V\mid I_7)\). The search extended this matrix one row at a time, trying every admissible row and tag value and checking all new linear combinations. With row and column sorting, the surviving tagged-matrix counts at depths \(0\) through \(7\) were **\(1,26,862,6972,5209,384,30,0\)**.

A separate enumeration up to index permutation also reached zero. At its final step, **1,013 of 1,037** extensions had a relation with \(p=m=5\), which forces the same tag to be both zero and nonzero. None of the remaining **24** admitted a compatible tag functional. No candidate counterexample survives.
