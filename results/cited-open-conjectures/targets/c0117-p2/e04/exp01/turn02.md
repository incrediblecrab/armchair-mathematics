REPORT:

**The full strip \(2\le r=m+n-d\le32\) is certified.** For every \(1\le m\le n\) in this strip, \(D=[x^d](P_{m-1}P_{n+1}-P_mP_n)\ge0\). No counterexample was found. The Newton-basis hypothesis succeeds through the largest requested deficit; this supports Conjecture 1.3 without settling larger deficits.

| Exact test | Positive | Zero | Negative |
|---|---:|---:|---:|
| Mixed Newton coefficients, \(m\ge2r+1\) | 23,374 | 31 | 0 |
| Univariate Newton coefficients, \(2\le m\le2r,\ n\ge2r\) | 44,702 | 0 | 0 |
| Direct coefficients \(D\), \(2\le m\le n<2r\) | 18,472 | 2,856 | 0 |

I computed \(A_j(s)=P_{s,s-j}\) by summing squared hook-length dimensions over shapes \((s-j,\mu)\) with \(\mu\vdash j\) and \(\mu_1\le s-j\). Every test used the **full** convolution
\[
D=\sum_{i=0}^r\bigl(A_i(m-1)A_{r-i}(n+1)-A_i(m)A_{r-i}(n)\bigr).
\]

For \(s\ge2j\), the hook formula makes \(A_j(s)\) a polynomial of degree \(2j\). The shifts cancel the degree-\(2r\) terms in \(D\), so mixed differences through total order \(2r-1\) suffice at \(t=m-2r-1=g=n-m=0\). Their nonnegativity certifies every \(t,g\ge0\), since each Newton basis term is \(\binom ti\binom gj\ge0\). For fixed smaller \(m\), the same argument uses \(\binom{n-2r}{k}\). All 1,085 mixed and 1,023 univariate differences checked at order \(2r\) vanished.

Every direct zero had \(d\le2\); the smallest positive direct value was \(D(3,3,4)=22-18=4\). The remaining case \(m=1\) follows by appending \(n+1\), which injects permutations of LIS length \(d-1\) into those of length \(d\) at size \(n+1\).
