REPORT:

No counterexample occurs in this rectangle-complement family at \(k=3\). The seed \(S=C((5,4,2),(3,2,2,2,1,1);3)\) is strictly positive in every degree from \(5\) through \(58\) and zero elsewhere.

Writing \([j]=1+q+\cdots+q^{j-1}\), the exact certificate is
\[
S=q^5[2]^3[3]^3[6]^2[7]^2R(q),
\]
where \(R(q)=\sum_{i=0}^{22}r_iq^i\), \(r_{22-i}=r_i\), and
\[
(r_0,\ldots,r_{11})=(3,6,10,10,14,18,25,27,29,30,36,38).
\]
Thus all 54 coefficients on the seed’s support are positive. Both endpoints equal \(3\); the two central coefficients, in degrees \(31\) and \(32\), equal \(10{,}604{,}067\).

The computation used the Schur Gram matrix from (2.1) on the 36 partitions dominated by \((5,4,2)\). Equation (1.1) fixed the leading Schur coefficient as \([13][12][8]^2[7][3]^3[9][4]^2\). Solving the 35 orthogonality equations degree by degree gave the factorization above. After clearing denominators, every equation had zero residual through degree \(187\), the full degree bound.

At \(B=3\), the computed lift multiplier is \(q^5[3][4][8][12][13]\). Each increment of \(B\) adds three full columns to the left of \(\mu_B\), preserving every old arm and leg and contributing nine new \(q\)-integers to the multiplier, along with \(q^9\). The stated complement identity therefore certifies positivity for every specified lift \(B\ge3\), not just the first one. This rules out the family, not a counterexample elsewhere.
