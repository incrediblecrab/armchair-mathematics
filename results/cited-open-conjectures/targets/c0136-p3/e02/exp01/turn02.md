REPORT:

The hypothesis is false: **none of the 8,614 admissible tuples has reduced denominator divisible by \(5^6\)**. The exact maxima are \(\nu_5(D_{10})=\nu_5(D_{11})=5\).

| \(g\) | Tuples tested | Tuples attaining exponent 5 | LCM of reduced denominators |
|---|---:|---:|---|
| 10 | 3,010 | 218 | \(D_{10}=2^{38}3^{14}5^5 7^3 11^2\cdot13\cdot17\cdot19\) |
| 11 | 5,604 | 895 | \(D_{11}=2^{41}3^{15}5^5 7^3 11^2\cdot13\cdot17\cdot19\cdot23\) |

The enumeration is exhaustive because \(\sum_i(a_i-1)=3g-3\) and \(a_i-1\ge1\): adding one to each part of every partition of 27 or 30 gives every top-degree tuple up to permutation. Each integral was evaluated by exact memoized DVV recursion with labelled multiplicities, then reduced before taking the LCM.

Independent KdV evaluations confirmed maximizers with **no** \(\tau_{12}\) marks:
\[
\langle\tau_2^5\tau_{23}\rangle_{10}
=\frac{1397337221}{594406696550400000},\qquad
\langle\tau_2^5\tau_{26}\rangle_{11}
=\frac{1371572659}{57063042868838400000}.
\]

The factorizations verify Conjecture 1.2(iii) for **every prime \(p\ge5\)** at both genera. They do not settle it in general.
