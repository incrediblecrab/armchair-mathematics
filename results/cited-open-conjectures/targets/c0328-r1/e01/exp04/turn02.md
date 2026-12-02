REPORT:

**The interval-cover hypothesis holds: there is no \(a=3\) counterexample.** For every \(2\le h\le12\) and \(4\le c\le36\), I computed the Gaussian polynomials from the paper’s product definition. Across 363 rectangles and 76,553 left-half degrees, the minimum of
\[
D(k)=[q^k](1-q)\bigl(G(3h,c)-G(3,hc)\bigr),\qquad G(r,s)=\begin{bmatrix}r+s\\r\end{bmatrix}_q,
\]
was exactly zero, even restricting to \(k\ge4\). The bound is sharp near the center: for \(c=4\) and every tested \(h\), \(D(6h-1)=0\), while \(D(6h)=\lfloor h/2\rfloor\).

**Why the certificate extends beyond the test.** Put \(d=hc\). Iterating (23) on \(G(3,d)\) leaves the tail \(q^{6h}G(3,d-4h)\), exactly the wide rectangle’s \((3^h)\) summand. At step \(i<h\), the two non-tail partitions \((1^3)\) and \((2,1)\) contribute left-half slopes of one at \(6i\) and one throughout \([6i+2,d+2i]\), respectively, and zero elsewhere.

For each \(i\), assign the wide partitions \((3^i,2^j,1^{3(h-i)-2j})\), \(0\le j\le h-i\). The \(j=0\) summand starts with coefficient one at \(6i\). For \(j>0\), write \(P_t=1+\cdots+q^t\). The summand is \(q^sP_AP_BP_C\), with \(s=6i+2j\), \(A=i(c-4)\), \(B=A+j(c-2)\), and \(C=B+(3(h-i)-2j)c\). Since \((1-q)P_C=1-q^{C+1}\) and \(C\ge B\), its slope is at least one throughout \([s,s+B]\). These intervals start two apart, have \(B\ge2\), and the last ends at \(d+2i\). Thus every required degree is covered. No partition is reused: its counts of threes and twos recover \((i,j)\).

The computation checked all 14,520 assigned non-tail summands. Every unused nonzero summand in (23) is a shifted product of symmetric unimodal Gaussian polynomials centered, after shifting, at \(3hc/2\); it cannot reduce a left-half slope. Hence \(D(k)\ge0\) throughout the left half for all \(h\ge2,c\ge4\). Palindromy gives nonnegative, unimodal coefficients. Up to swapping the wide sides, this covers every nontrivial \(a=3\) case, since \(3\mid bc\); a side equal to three gives identical rectangles.
