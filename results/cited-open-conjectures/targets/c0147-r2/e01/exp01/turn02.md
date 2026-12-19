REPORT:

**No counterexample in the two boundary strips.** At \(k=2\), all 68 requested Schur coefficients were certified as complete polynomials, not just through \(q^{64}\). Of these, 38 vanish identically. Each of the other 30 has a strictly positive integer coefficient at every degree from its first nonzero term to its last.

| \(N\) | Strip \(2\lambda_1-N=1\): nonzero/tested | Strip \(2\lambda_1-N=3\): nonzero/tested | Exterior controls, all zero |
|---:|---:|---:|---:|
| 9 | 3/6 | 7/8 | 2 |
| 13 | 3/10 | 7/12 | 9 |
| 17 | 3/15 | 7/17 | 21 |

**Exactness certificate.** Let \(H=B[T,T]\) and \(G=\prod_{c\in\mu}[\operatorname{arm}(c)+2(\operatorname{leg}(c)+1)]_q\). In each case \(|T|=12\) and \(H(0)=I\). The integer recurrence for \(Hw=G e_\mu\) gave \(F_\lambda=B[\lambda,T]w\). Writing \(D=\deg G\) and \(n=N+5\), the adjugate formula bounds the degree of \(\det(H)F_\lambda\) by \(K=D+12n\). The computed coefficients vanished from \(D+1\) through \(K\), with \((D,K)=(68,236),(114,330),(176,440)\), respectively. Thus the degree-\(D\) truncation is exact: after multiplication by \(\det H\), the difference has degree at most \(K\) and vanishes through degree \(K\).

For an explicit boundary value, at \(\mu=(17,3,2)\) and \(\lambda=(9,8,3,2)\), where \(\lambda_1+\lambda_2=17\), the normalized coefficient begins \(q^8+22q^9+249q^{10}+1934q^{11}\), and its \(q^{64}\) coefficient is exactly \(2{,}855{,}961{,}265{,}462{,}083\). Increasing \(N\) added zero polynomials but no new nonzero shapes by count in either strip. This rules out the proposed counterexample search for these parameters; it does not settle Haglund’s conjecture.
