REPORT:
The Newton-basis hypothesis holds for all 24 lower-half gap polynomials. Of the 1,080 mixed forward differences with \(a+b\le 8\), **972 were positive, 108 were zero, and none were negative**. Together with reciprocity and the prior window certificates, this proves nonnegativity in every degree for the three specified Schur coefficients, for every positive integer \(k\). No counterexample was found.

| \(\lambda\) | Least strictly positive difference for each \(m=0,\ldots,7\), in order |
|---|---|
| \((3,2,2,1,1)\) | 7, 7, 1764, 38780, 280462, 1047858, 2460836, 3993675 |
| \((3,3,1,1,1)\) | 3, 3, 756, 16620, 120198, 449082, 1054644, 1711575 |
| \((2,2,2,2,1)\) | 4, 4, 1008, 22160, 160264, 598776, 1406192, 2282100 |

The exact numerator computation used all \(9!\) standard fillings and verified dominance triangularity, the leading cell product (1.1), and orthogonality to every strictly lower monomial using (2.1). All zeros occurred at \(m=0\) with \(b>0\), where \(F_0\) is independent of \(y\). For \(1\le m\le7\), all 45 differences per shape were strictly positive.

Since \(F_m\) has total degree at most eight, these differences give its entire expansion in \(\binom{x}{a}\binom{y}{b}\). The constant coefficient \(F_m(0,0)\) was positive in every case, so \(F_m(x,y)>0\) throughout each tested gap, not just at the interpolation points. This closes the gaps for these three pairs; it does not settle Haglund’s conjecture in general.
