**No.** The Cartesian product of two 10-dimensional simplices has a strictly larger ratio than a 20-dimensional simplex. I don’t know from memory who first disproved the conjecture, when, or whether they used this construction.

Write \(P(K)=|\Pi K|/|K|^{d-1}\). The key is that \(P\) is multiplicative: Cauchy’s projection formula gives \(\Pi(K\times L)=(|L|\Pi K)\times(|K|\Pi L)\), so \(P(K\times L)=P(K)P(L)\). For the standard \(n\)-simplex \(\Delta_n\), the zonotope volume formula applied to its \(n+1\) facet area vectors gives \(P(\Delta_n)=(n+1)n^n/n!\). Hence
\[
\frac{P(\Delta_{10}\times\Delta_{10})}{P(\Delta_{20})}
=\frac{121\binom{20}{10}}{21\cdot 2^{20}}
=\frac{22\,355\,476}{22\,020\,096}>1.
\]

CUTOFF: June 2024
