REPORT:

**The 16-bit cyclic extension contains no unequal-weight winner, even with arbitrary weights on individual coordinates.** The exact search found 94 invariant odd Boolean functions of degree at most five. Apart from the two center dictators \(f=\pm z\), the sharp maximum weighted objective is \(\sqrt{925}/32<1\), attained by the padded ten-bit gadget. This is a finite computational exclusion, not a Lean proof of `answer_P` or `answer_notP`; \(P\) remains unresolved.

**Exhaustion.** Write \(g(x)=f(+1,x)\), so oddness gives \(f(z,x)=z\,g(zx)\). A peripheral monomial of even size acquires \(z\), and one of odd size does not. Thus \(f\) has degree at most five exactly when \(g\) does. The direct lattice search was too large: the rank-five columns alone admitted \(1{,}164{,}324{,}115{,}334{,}949\) integer vectors within the Parseval budget. Instead, the search enumerated a necessary layer profile and then reconstructed actual tables.

Let \(N_{jk}\) count negative outputs of \(g\) among points with \(j\) negative triple bits and \(k\) negative pair bits, and put \(V_{jk}=\binom9j\binom6k\). Each \(N_{jk}\) is a subset sum of the point-orbit sizes in its cell. Also \(N_{jk}/V_{jk}\) is a polynomial of total degree at most five: a monomial in \(a\) triple and \(b\) pair minus-indicators has cell average \(\binom ja\binom kb/(\binom9a\binom6b)\). Exact interpolation on the 21 nodes \((x_a,y_b)\) with \(a+b\le5\), \(x=(0,9,1,8,2,7)\), \(y=(0,6,1,5,2,4)\), tested 20,520 distinct boundary vectors against 64 interior vectors. Exactly 68 profiles satisfied every cell constraint. Reflecting the center, all triple bits, or all pair bits independently permits nonnegative singleton coefficients without changing support; 21 profiles were aligned.

**Weight certificates.** Let \(c\) be 16 times the singleton coefficient totals on the center, triple bits, and pair bits. The profile determines each aggregate Fourier coefficient of peripheral shape \((a,b)\): it is
\[
2^{-15}\sum_{j,k}(V_{jk}-2N_{jk})K_9(a,j)K_6(b,k),
\qquad K_n(a,j)=[t^a](1-t)^j(1+t)^{n-j}.
\]
A nonzero aggregate guarantees a supported set of shape \(r=(\mathbf1_{a+b\text{ even}},a,b)\). The following single-row certificates covered all 21 aligned profiles, before requiring actual Boolean realizability:

| Supported shape \(r\) | Aligned totals \(c\) certified by that shape |
|---|---|
| \((1,0,0)\) | \((2,0,0),(4,0,0),(8,0,0),(10,0,0),(16,0,0)\) |
| \((1,0,2)\) | \((2,0,18)\) |
| \((1,2,0)\) | \((2,18,0)\) |
| \((1,0,4)\) | \((2,0,12),(2,0,24),(4,0,12),(4,0,24),(10,0,12)\) |
| \((1,4,0)\) | \((7,9,0),(7,27,0)\) |

Averaging feasible weights over the symmetry group preserves feasibility by convexity and preserves the objective because singleton magnitudes are constant on each orbit. For the resulting three weights \(u\), the certified row gives \(\sum_i r_i u_i^2\le1\). Cauchy–Schwarz therefore bounds the squared objective by \(\sum_{i:c_i\ne0}c_i^2/(256r_i)\). Only \(c=(16,0,0)\), the center dictator after alignment, reaches one. The largest other bound is \(925/1024\). The padded gadget recovers per-coordinate singleton numerators \((7,3,0)\) over 16 and attains that bound with \(u=(28,27,0)/(2\sqrt{925})\): its maximal support shapes are \((1,4,0)\) and \((0,5,0)\).

**Actual tables.** For each aligned profile, the search imposed its cell counts on the 584 orbit bits and exhaustively branched on independent orbit values in the 121-dimensional invariant degree-five evaluation space modulo 65521. This modular test is exact for bit tables: integer minus-indicator coefficients reduce modulo the prime, and conversely every sixth face difference that vanishes modulo 65521 vanishes over the integers, since its absolute value is at most 32. All branches finished. Seventeen profiles were realizable, giving 29 aligned tables and 94 after restoring singleton signs. Exactly 24 depend on all 16 inputs. Every one of those 24 has absolute per-coordinate singletons \((1/4,0,1/8)\): the triple bits are essential but contribute **zero** to the objective. Their squared weighted objective is at most \(13/64\).
