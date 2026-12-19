REPORT:

**No counterexample: all 16 tested lifts satisfy (2) as a polynomial identity**, not just at \(q=2\). Their bounded-block traces at \(q=2\) varied from 7360 to 7540, but every exact integer determinant was
\[
\det S_2=1{,}398{,}101^{15}\,21^{21},\qquad v_7(\det S_2)=21.
\]

**Objects tested.** The seed chirotope on labels \(0,\ldots,8\), in lexicographic order of increasing triples, was `-++++++++++++--------+--++++++++++--------+++++++---++--++++++++-------------------+`. This labeling was reconstructed offline, not verified against the catalog labeling. It passed all 630 uniform Grassmann–Plücker sign checks. Nonrealizability was certified by strict bracket-product inequalities whose product, with positive integer multiplicities, cancels to \(1>1\). I took \(g=0\), adjoined coloop \(9\), then added \(n=10,11\) using the all-positive list \((s,s+1,\ldots,n-1,0,\ldots,s-1)\), independently taking \(s=0,1,2,3\) at each step.

Every lift retained the nonrealizable restriction and passed the independent-zero-set check for every feasible covector. Each had 176 feasible topes, 64 bounded. The only proper cyclic flats of \(M_0\) were \(\varnothing\) and \(\{1,\ldots,8\}\), with computed exponents 15 and 21, respectively.

**Polynomial certificate.** I formed \(S_q\) from common-face counts by dimension. At all primitive 11th and 3rd roots of \(q\), modular elimination gave coranks at least 15 and 21, respectively. For each lift, the product of the 14–15 primes used exceeded twice the coefficient bound for the relevant minor remainders modulo the cyclotomic polynomials. Thus those remainders vanish over \(\mathbb Z\), not merely modulo the tested primes. Tope parity gives the same multiplicities at the negatives of the roots. The resulting divisor \([11]_{q^2}^{15}[3]_{q^2}^{21}\) has degree \(384=6\cdot64\), the determinant’s degree bound; the exact value at \(q=2\) fixes the remaining constant to one.

This rules out all 16 specified shift pairs **for the recorded seed labeling**. It supports the conjecture without deciding it for other affine oriented matroids.
