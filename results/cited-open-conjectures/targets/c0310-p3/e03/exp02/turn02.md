REPORT:

Redistributing gaps at fixed total degree produced **no counterexample**. All **26,768 monomial coefficients** across the 112 prescribed minors were strictly positive. This excludes the entire tested family and supports, but does not prove, Conjecture 8.1.

| Rank \(r\) | Degree \(S\) | Minors | Positive coefficients | Zero or negative |
|---:|---:|---:|---:|---:|
| 8 | 124 | 16 | 2,000 | 0 |
| 10 | 197 | 32 | 6,336 | 0 |
| 12 | 287 | 64 | 18,432 | 0 |

For each minor \(D\), exact Bareiss elimination gave \(D(1,B)\), using \(B=2^{642},2^{1072},2^{1650}\) at the respective ranks. Since every coefficient has absolute value less than \(B/2\), balanced digit \(k\) recovers \([a^{S-k}b^k]D\) exactly. Both endpoint digits matched \(\prod_{j\in J}j!\prod_{p<q}(j_q-j_p)\), and each digit sum matched a separate determinant at \(a=b=1\).

Every coefficient list was symmetric and increased strictly through \(\lfloor S/2\rfloor\). Gap placement did affect magnitude: at rank 8, switching the fourth block inward raised the midpoint coefficient in four configurations and lowered it in the other four. Neither direction caused a sign change anywhere in the polynomial.
