**No.** In dimension \(20\), the Cartesian product of two \(10\)-simplices has a strictly larger ratio than a \(20\)-simplex. I don’t know from memory who first disproved the conjecture, when, or whether this was their construction.

Write \(P(K)=|\Pi K|/|K|^{d-1}\). The key is that \(P\) is multiplicative: the facet formula for projection bodies gives \(\Pi(K\times L)=(|L|\,\Pi K)\times(|K|\,\Pi L)\), so \(P(K\times L)=P(K)P(L)\). For the standard \(n\)-simplex \(T_n\), the projection body is a zonotope whose \(n+1\) generators have equal absolute \(n\)-by-\(n\) determinants. This gives \(P(T_n)=(n+1)n^n/n!\). Hence
\[
\frac{P(T_{10}\times T_{10})}{P(T_{20})}
=\frac{121\binom{20}{10}}{21\cdot 2^{20}}
\approx 1.01523>1.
\]
That disproves the all-dimensions claim. In dimension \(2\), by contrast, the projection body is a rotated difference body, and the Rogers–Shephard inequality gives equality precisely for triangles.

CUTOFF: June 2024
