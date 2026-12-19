REPORT:

**No counterexample.** Every one of the 1,899 odd primes \(p\le 16{,}384\) has a proposed order class with fewer zero incidences than candidates. At **all 872 primes above 8,192**, both classes separately satisfy the strict inequality. The hypothesis looks promising, but this finite test does not prove it or Conjecture 1.7 for all primes.

| Prime range | Order \(d\) | Candidates | Zero incidences | Distinct candidates hit | Classes with \(I_d\ge n_d\) |
|---|---|---:|---:|---:|---:|
| \(3\)–\(8191\) | \(p+1\) | 729,260 | 390,594 | 302,229 | 5 |
| \(3\)–\(8191\) | \((p+1)/2>2\) | 547,128 | 284,211 | 221,983 | 5 |
| \(8209\)–\(16381\) | \(p+1\) | 1,995,156 | 1,039,582 | 810,404 | 0 |
| \(8209\)–\(16381\) | \((p+1)/2\) | 1,492,102 | 763,912 | 598,606 | 0 |

**Tightest cases.** Measuring proximity to failure by \(\min_d I_d/n_d\), the maximum was \(31/39\) at \(p=157\): the two classes had 35 and 31 incidences among 39 candidates each, hitting only 24 and 18 distinct candidates. In the new range the maximum fell to \(239/432\) at \(p=9619\), from \(956/1728\) and \(488/864\). In absolute counts, the smallest \(\max_d(n_d-I_d)\) was 1 at \(p=3,5,7\); above 8,192 it was 449 at \(p=8609\), where the two deficits were 444 and 449. No prime required a search of the remaining classes.

**Exact survivor certificates.** Write \(m=(p-1)/2\) and \(H_m(c)=\prod_{r=0}^{m}Q_r(c)\). Each entry below gives \((c,H_m(c)\bmod p)\); in every entry \(c^m\equiv-1\pmod p\). Thus each listed \(c\) is a nonresidue and survives every row, including \(m\).

| \(p\) | Order \(p+1\) | Order \((p+1)/2\) |
|---:|---:|---:|
| 157 | \((15,10)\) | \((21,78)\) |
| 8609 | \((3,7838)\) | \((12,3247)\) |
| 9619 | \((2,4380)\) | \((11,4561)\) |
| 16381 | \((6,12343)\) | \((24,1153)\) |

To reproduce the counts, take a generator \(t\) of the norm-one group and enumerate \(1\le k\le m\), one exponent per inverse pair. With \(s=t^k+t^{-k}\), use \(c=(s+2)/(s-2)\) in class \(d=(p+1)/\gcd(k,p+1)\). Each class size was checked against \(n_d=\varphi(d)/2\). Starting from \(A_0=A_1=1\), compute
\[
A_{r+1}=(2r+1)c^{r\bmod 2}A_r-r^2A_{r-1}\pmod p,\qquad 1\le r<m.
\]
Since \(A_r=r!Q_r(c)\) and \(r!\) is invertible throughout, its zeros give the exact incidences, and \(\prod_{r=0}^m(A_r/r!)\) gives the certificate residue.
