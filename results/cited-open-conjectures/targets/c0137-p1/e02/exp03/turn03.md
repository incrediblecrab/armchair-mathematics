REPORT:

**No counterexample was found.** The proposed two-root cubic fiber is impossible for all four values \(m=55,85,187,385\) and **every prime \(r\)**, not just the 15 primes from 59 through 127. This rules out the mechanism, not other ways the non-cyclotomic part might factor.

On the 60-pair grid, write \(\Phi_m(x)=A(y)+xB(y)+x^2C(y)\), with \(y=x^3\), and set
\[
K=B^3-yC^3,\qquad H_r=(A+\Phi_{3r})C-B^2.
\]
The exact gcd \(\gcd(K,H_r)\) was \(1\) in all 45 cases with \(m=55,85,187\). For \(m=385\), its only factors not dividing \(yC\) were \(y^8+1=\Phi_{16}(y)\), occurring at \(r=73,89\); those fibers are torsion. At the seed \((531,55)\), \(\gcd(S,x^{308}-1)=x^2+1\), so stripping leaves degree \(346\), and the fiber gcd is \(1\).

**All-prime certificate.** Exact factorization over \(\mathbb Q[y]\) gave \(K=h\) irreducible of degree \(39,63,159\) for the first three \(m\), respectively. For \(m=385\),
\[
K=-(y^8-1)^3(y^8+1)h,\qquad h\ \text{monic irreducible of degree }206.
\]
Thus in each case there is just one possible non-cyclotomic \(h\). The table gives a root \(b\) of that \(h\) modulo \(\ell\), with \(C(b)\ne0\). All entries are residues modulo \(\ell\), with \(M=(b^2+b+1)(B(b)^2/C(b)-A(b))\).

| \(m\) | \(\ell\) | \(b\) | \(A(b),B(b),C(b)\) | \(M\) | \(4M-3\) | \(H_3(b)\) |
|---:|---:|---:|:---|---:|---:|---:|
| 55 | 23 | 2 | 21, 7, 22 | 16 | 15 | 18 |
| 85 | 23 | 14 | 8, 8, 14 | 6 | 21 | 18 |
| 187 | 43 | 41 | 33, 38, 11 | 29 | 27 | 19 |
| 385 | 19 | 12 | 9, 14, 6 | 17 | 8 | 16 |

For a prime \(r\ne3\), if \(h\mid H_r\), the identity \(\Phi_3(y)\Phi_{3r}(y)=y^{2r}+y^r+1\) forces \(u=b^r\) to satisfy \(u^2+u+1=M\). But in every row \((4M-3)^{(\ell-1)/2}\equiv-1\pmod\ell\): the discriminant is a nonsquare, so **no** \(u\) works. For \(r=3\), the nonzero \(H_3(b)\) excludes divisibility directly. Hence increasing \(r\) cannot produce the sought factor for these \(m\); Nicol’s conjecture remains unresolved.
