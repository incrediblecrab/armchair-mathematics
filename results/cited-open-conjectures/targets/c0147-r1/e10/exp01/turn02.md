REPORT:

**No counterexample exists for \(|\mu|\le 9\), for any positive integer \(k\).** The exact computation covered all 96 nonempty source partitions and all 1,818 same-size source–target pairs. Of these, 917 vanish by dominance; all 901 remaining pairs passed. The empty partition gives \(1\). This establishes the bounded-size hypothesis, not Haglund’s conjecture in general.

| Exact certificate entries | Positive | Zero | Negative |
|---|---:|---:|---:|
| Direct coefficients, \(1\le k\le A\) | 1,109,552 | 141,027 | 0 |
| Fixed-remainder Newton coefficients, \(k>A\) | 1,037,492 | 179,454 | 0 |
| Variable-remainder Newton coefficients, \(k>A\) | 408,312 | 86,714 | 0 |

**Numerator reconstruction.** Set \(n=|\mu|\), \(A=\sum_c\operatorname{arm}(c)\), \(B=\sum_c(\operatorname{leg}(c)+1)\), and \(N=[s_\lambda]J_\mu\). Simultaneous inversion of \(q,t\) scales (2.1) uniformly in degree \(n\), leaving the monic \(P_\mu\) invariant. Thus (1.1) gives \(N(q,t)=(-1)^nq^At^BN(q^{-1},t^{-1})\), bounding the bidegree by \((A,B)\). Gram–Schmidt using (2.1), followed by multiplication by the cell product (1.1), therefore recovers every \(N_{ij}=[q^it^j]N\) from degree \(i+Kj\) at \(t=q^K\), with \(K=1+\binom n2>A\). Reconstruction modulo \(998244353\) and \(469762049\) was exact: (2.5) bounds each monomial coefficient at a fixed bidegree by \(2^n n!\), and Schur alternant extraction uses at most another \(n!\) terms. Twice this bound is below the product of the primes.

**Why the certificate covers every \(k\).** The normalized specialization is a polynomial of degree at most \(D=A+kB-n\): at \(q=1\) the specialized norms in (2.1) tend to \(z_\rho/k^{\ell(\rho)}>0\), so Gram–Schmidt is regular there, and (1.1) supplies all \(n\) factors of \(1-q\). Its degree-\(d\) coefficient is exactly
\[
\sum_{i+kj\le d}N_{ij}\binom{d-i-kj+n-1}{n-1}.
\]
For \(k>A\), write \(d=mk+r\), \(0\le r<k\). Since \(D<(B+1)k\), only \(0\le m\le B\) is needed. The included terms are precisely those with \(j<m\), together with \(j=m,\ i\le r\). For each fixed \(r<A\), put \(k=A+1+y\); for \(r\ge A\), put \(r=A+x,\ k=A+1+x+y\). On each region the sum is a polynomial of total degree at most \(n-1\). Its forward differences at the origin are its coefficients in the binomial basis. **All 1,711,972 such differences were nonnegative**, certifying nonnegativity on the entire integer tail rather than just at the sampled \(k\).
