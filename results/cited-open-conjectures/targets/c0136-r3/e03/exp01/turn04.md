REPORT:

No counterexample. Buryak’s formula gives the conjectured **upper bound for every \(g\ge2\) and prime \(p\ge5\)**. Exact descendant integrals attain it at both requested pairs: \(\nu_5(D_{22})=11\) and \(\nu_7(D_{22})=7\). Thus any counterexample would have to be a **deficit** at another pair \((g,p)\).

**Genus-22 certificates.** Exact DVV recursion, starting from the genus-zero multinomial formula and \(\langle\tau_{3g-2}\rangle_g=1/(24^g g!)\), gives the following. Repetition denotes distinct labeled marks, with no symmetry-factor division.

| \(p\) | Integral \(I\) | Exact reduced value | \(p^{\lfloor44/(p-1)\rfloor}I\bmod p\) |
|---|---|---|---:|
| 5 | \(\langle\tau_2^{11}\tau_{53}\rangle_{22}\) | \(34604854595000535384042637/21588545411419393908929224035532800000000000\) | 3 |
| 7 | \(\langle\tau_3^{7}\tau_{50}\rangle_{22}\) | \(4631805221679204977743019537/23132067346139361125046638165397229094830080000000\) | 5 |

Both tuples are admissible: their exponent sums are \(75=63+12\) and \(71=63+8\). The nonzero residues certify valuations exactly \(-11\) and \(-7\).

**Why the upper bound holds.** In Buryak’s permutation formula for \(n\ge2\), select degree \(2d_j+1\) from each \(\zeta\)-factor and group terms by \(h=\sum_j d_j\). The scalar denominator is \(4^h\prod_j(2d_j+1)!\). Legendre’s formula gives
\[
(p-1)\sum_j\nu_p((2d_j+1)!)\le\sum_j2d_j=2h.
\]
Clearing the determinant denominators therefore gives a polynomial with \(p\)-integral coefficients after scaling by \(p^{\lfloor2h/(p-1)\rfloor}\).

Dividing those determinants back out costs no \(p\)-adic precision. To see polynomiality, write \(v_i=(a_i,x_i)\). The first edge determinant cancels against its own \(\zeta\)-factor. At any remaining possible pole \(\det(v_i,v_j)=0\), pair the permutations in which \(i,j\) are adjacent by swapping them. On that divisor the two vectors are proportional, so the two corresponding \(\zeta\)-arguments exchange. The neighboring determinant ratios cancel, with the interior \(x\)-prefactor supplying the ratio if the pair is terminal. The edge determinant changes sign, so the simple poles cancel in each homogeneous sum. The common denominator is a product of primitive determinants; Gauss’s lemma then passes the same valuation bound to the polynomial quotient.

The grading gives the crucial identity **\(g=h+c\)**. Before Gaussian moments the bidegree in \((a,x)\) is \((2h,2h+n-2)\). A surviving moment replaces \(a_i^{2r}\) by \((-1)^r(2r-1)!!\,x_i^r\), an integer multiplier, giving \(x\)-degree \(3h+n-2\). Writing \(s=\sum_i x_i\), the exponential term \(s^{3c}/(24^c c!)\) and final division by \(s\) bring the degree to \(3(h+c)+n-3\). The total denominator cost is at most
\[
\left\lfloor\frac{2h}{p-1}\right\rfloor+\nu_p(c!)
\;\le\;\left\lfloor\frac{2(h+c)}{p-1}\right\rfloor.
\]
The final division is exact in stable genus because the result is the descendant polynomial, and \(s\) is primitive. The one-mark case follows directly from \(1/(24^g g!)\).

As an exact computational check, symbolic determinant division, Gaussian moments, and final division by \(s\) reproduced the bound coefficientwise for all 278 coefficients in the tested ranges \(n=2,\ 1\le g\le4\); \(n=3,\ 1\le g\le3\); and \(n=4,\ 1\le g\le2\), at both primes. The upper-bound hypothesis holds; what remains unresolved for Conjecture 1.2(iii) is attainment in general.
