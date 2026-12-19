REPORT:

No counterexample exists at size 14. The exact computation certified Schur positivity for all 115 sources outside the paper’s hook and two-column theorems, for every \(k=-m<0\). Combined with the reported results through size 13, **a counterexample must have \(|\mu|\ge15\)**. This rules out the size-14 hypothesis, not a failure at larger sizes.

Both priority diagonals vanished. In each case the surviving Schur coefficients were nonnegative, with a unique dominance-maximal surviving target. The coefficients below use the normalization \(F_m=q^{Bm}J_\mu(x;q,q^{-m})/(q-1)^{14}\), where \(B=\sum_c(\operatorname{leg}(c)+1)\).

| \(\mu\) | \(m\) | Surviving / dominated targets | Maximal survivor \(\lambda\) | \([s_\lambda]F_m\) |
|---|---:|---:|---|---|
| \((5,4,3,2)\) | 1 | 44 / 64 | \((4,4,3,2,1)\) | \(q^{16}(1+q)^4\) |
| \((7,4,3)\) | 2 | 83 / 99 | \((6,4,3,1)\) | \(q^{24}(1+q)^8(1+q+q^2)^4\) |

Vertical Pieri reconstruction followed by the cell product (1.1) computed \(J_\mu\) **before specialization**, avoiding poles of \(P_\mu\). The three-prime CRT modulus \(988393890385622438779027457\) exceeds twice the coefficient bound \(2^{14}(14!)^2\) from (2.5), so the signed reconstruction is exact.

Writing \(D=\sum_c\operatorname{arm}(c)\), the sweep covered 6,962 dominated source–target pairs. For \(1\le m\le D\), all 2,566 source–parameter pairs divided exactly by \((q-1)^{14}\), yielding **80,815,824 positive, 6,307,619 zero, and no negative** scalar coefficients.

For \(m>D\), exact division at \(D+1,\ldots,D+14\) certified divisibility identically in \(m\): each numerator derivative of order \(r<14\) at \(q=1\) is polynomial in \(m\) of degree at most \(r\). Writing \(d=hm+s\), the quotient coefficients then have degree at most 13 in the fixed-residue or mixed-difference parametrization. All **73,423,882 fixed-residue differences** and **21,199,080 mixed differences** were nonnegative. They are the coefficients in the corresponding Newton binomial expansions, so this certifies the entire tail, not just the sampled parameters.
