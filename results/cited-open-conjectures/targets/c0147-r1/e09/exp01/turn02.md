REPORT:

**No counterexample exists for \(\mu=(4,3,2)\).** All 17 dominated Schur targets pass for every positive integer \(k\); the other 13 partitions of 9 have zero coefficient by triangularity. This establishes the proposed hypothesis for this shape, not Haglund’s conjecture in general.

I extracted \(N_{ij}=[q^it^js_\lambda]J_{(4,3,2)}\) for all targets in one enumeration of the \(9!=362{,}880\) standard fillings using (2.3)–(2.4). I independently checked the resulting bivariate polynomials against triangularity, the diagonal cell product (1.1), and orthogonality (2.1). Every dominated numerator was nonzero and had actual \(q\)-degree \(I=10\).

| Exact check across all 17 targets | Positive | Zero | Negative |
|---|---:|---:|---:|
| Coefficients through the midpoint, \(1\le k\le10\) | 6,960 | 690 | 0 |
| Newton coefficients for fixed \(0\le r<10\) | 10,827 | 1,413 | 0 |
| Mixed Newton coefficients for \(10\le r<k\) | 5,508 | 612 | 0 |
| Newton coefficients at \(d=8k\) | 153 | 0 | 0 |

**Why the certificate covers all \(k\).** Polynomiality follows from (1.1): at \(q=1\) the specialized inner product has positive norms \(z_\rho/k^{\ell(\rho)}\), so the monic \(P_\mu\) is regular there, and each of the nine cell factors supplies a factor \(1-q\). Reciprocity pairs degrees \(d\) and \(16k+1-d\), so it suffices to check \(d\le8k\).

For \(k>10\), write \(d=mk+r\). The exact coefficient is
\[
\sum_{i+kj\le d}N_{ij}\binom{d-i-kj+8}{8}.
\]
For \(m=0,\ldots,7\), the included terms are fixed on each prescribed region: use \(k=11+y\) for fixed \(r<10\), and \((r,k)=(10+x,11+x+y)\) otherwise. The sum is then a polynomial of total degree at most eight, as it is on the separate boundary \(d=8k\). Thus forward differences through total order eight, computed using only \(11\le k\le19\), give the **exact** binomial-basis expansions. All 18,513 Newton coefficients were nonnegative, certifying every remaining integer point without extrapolating from a finite positivity trend.
