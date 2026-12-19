REPORT:

**No counterexample.** The \(q=1\) numerator method certified Schur nonnegativity for every positive integer \(k\) for 50 pairs \((\mu,\lambda)\). This includes **every** \(\lambda\le(4,3,3,3,2,1)\); the other Schur coefficients vanish by triangularity. The result supports Haglund’s conjecture but does not prove it in general.

| \(\mu\) | \(\lambda\) tested | First-order tail cutoff | Taylor tail cutoff | Positive / zero coefficients checked below Taylor cutoff |
|---|---|---:|---:|---:|
| \((4,3,2,1)\) | \((3,2,2,2,1)\) | 218 | 2 | 0 / 21 |
| \((4,3,3,3,2,1)\) | All 48 dominated partitions | 1,781–45,379 | 1–17 | 16,775 / 4,913 |
| \((8,4,4)\) | \((6,6,3,1)\) | 38,595 | 13 | 2,290 / 113 |

Cutoffs are inclusive and, for the tall shape, depend on \(\lambda\). The finite checks omit the previously certified tall cases \(k=3,4\) and wide case \(k=2\). No finite check gave a negative coefficient.

For the staircase target, exact recovery at \(t=q^{11}\) gave
\[
N(q,0)=q^2(2+2q+q^2),\qquad
N(1,t)=5(1-t)^4(1-t^2)^3(1-t^3)^2(1-t^4),\qquad L=5614.
\]
The proposed absolute-error inequality gives the valid but loose cutoff \(1{,}010{,}520{,}000{,}000\). Keeping only the negative part of the error reduced it to **218**. Directly checking \(1\le k\le217\) then gave **472,392 positive coefficients, 885 zeros, and none negative**. Only \(k=1\) vanished identically.

The refinement bounds individual coefficients. For each row \(V_0(q)=[t^j]N(q,t)\), iterate \(V_{s+1}=(V_s-V_s(1))/(1-q)\). Keep the first \(H\) Taylor terms exactly; replace the residual \(V_H\) by the sum of its negative coefficients, placed at degree zero. This is a lower bound after convolution with \((1-q)^{-(n-H)}\), whose coefficients are nonnegative and nondecreasing. On each strip \(d=jk+u\), substitute \(k=K+x\) and \(u=(k-1)z/(1+z)\). After clearing \((n-1)!(1+z)^{n-1}\) as a positive multiplier, the lower-bound polynomials had **no negative coefficients** in \(x,z\). The \(d<k\) range follows from \(N(q,0)\), and reciprocity covers the upper half. Independent Gram computations from (2.1) and the cell product (1.1) reproduced the numerator tables.

For the staircase, orders \(H=1,\ldots,9\) gave cutoffs \(218,17,6,4,3,2,2,2,2\). The distinction between a failed bound and a counterexample is visible already at \(k=2,d=20\): the first-order lower bound was \(-97{,}876{,}790\), the ninth-order lower bound was \(61{,}180\), and the **exact Schur scalar was \(61{,}186\)**.
