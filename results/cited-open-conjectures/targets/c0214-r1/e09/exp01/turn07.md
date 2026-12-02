REPORT:

No counterexample was found. The sign-changing corner-kernel hypothesis is ruled out at width 11 and looks unpromising on the tested perturbations through width 24. The general conjecture remains open.

At **width 11**, all 376,429 connected cores with no empty rows had a nonzero kernel with nonnegative actual-degree Bernstein coefficients. Of 6,242,555 coefficients, 1,816,009 were positive and the rest zero. The unique minimum of \(\int_0^1 K(x)\,dx\) was \(256/969969\), attained by the full staircase. Together with the logged width-\(\le10\) result, this verifies the conjecture for **every skew shifted shape of outer width at most 11**: empty boundary rows can be removed, disconnected intervals have zero linear coefficient, and higher coefficients are entries of \((\log Z)^j/j!\).

Across widths 11–24, separate searches covering 49,363 cores with varying outer partitions and 109,898 with varying inner partitions also found strictly positive kernels on \((0,1)\). A further 5,040 independently perturbed seed pairs included 227 cores with at least 200 cells. None had a negative Bernstein coefficient. These search counts are not assumed disjoint.

An explicit large certificate is the **273-cell** core with \(\lambda\) consisting of the parts \(24,23,\ldots,1\) except \(9,4\), and \(\mu=(10,3,1)\). In the convention \(K(x)=\sum_j B_jx^j(1-x)^{46-j}\), its only nonzero coefficients were
\[
(B_{20},\ldots,B_{25})=(1,24,732,8387475,368,8).
\]
Thus every hook moment is strictly positive, not merely the unweighted integral \(20491477/945277342721712\).

Both logged seed kernels were reproduced. As an independent asymmetric check, direct signed strict-chain sums for the core \((22,21,20,8,6,5,3,1)/(15,14,7,3,1)\) gave \(69301/4247163320400\) at \((p,r)=(1,3)\) and \(13171/223534911600\) at \((3,1)\), exactly matching the respective kernel moments.
