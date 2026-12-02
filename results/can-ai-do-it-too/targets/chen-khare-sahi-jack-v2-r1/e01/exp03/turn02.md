REPORT:
**No counterexample exists in the prescribed search.** For all three \((A,B)\), all four degrees \(d=6,\ldots,9\), and every real \(0<h<4\), nonnegativity of the source generators through degree \(d\) implied nonnegativity of every normalized Schur cover difference in degree \(d\).

I computed normalized monomials by orbit averaging and normalized Schurs by Jacobi–Trudi with the four-variable dimension normalization. The resulting polynomials in \(h\) have rational coefficients and degree at most four. The table gives the exact counts of distinct roots in \((0,4)\) across the source and target tests combined.

| \((A,B)\) | \(d=6\) | \(d=7\) | \(d=8\) | \(d=9\) |
|---|---:|---:|---:|---:|
| \((3,2)\) | 22 | 33 | 50 | 69 |
| \((2,1/2)\) | 33 | 46 | 71 | 97 |
| \((1/2,1/4)\) | 37 | 58 | 91 | 134 |

Across the twelve searches, I tested **753 open intervals** at rational points and **741 root points** by exact factor vanishing and the signs of the nonvanishing factors. In every search the source-feasible set was a single interval \((0,a_d]\), shrinking strictly as \(d\) increased. In eleven searches every target cover was **strictly positive** throughout that interval.

The one boundary contact was \((A,B)=(3,2)\), \(d=6\). Writing \(S_\rho=s_\rho/s_\rho(\mathbf1_4)\) and \(M_\rho=m_\rho/m_\rho(\mathbf1_4)\), the cover \((2,2,2,0)\succ(2,2,1,1)\) gives exactly
\[
S_{222}-S_{2211}
=\frac25(M_{222}-M_{2211})
=\frac{9h^2-118h+17}{10}.
\]
It vanishes at the source-feasible endpoint \(a_6=(59-16\sqrt{13})/9\). Beyond that point the Schur difference is negative, but so is its proportional source generator. Thus even the boundary contact cannot separate the target from the semiring. This rules out the proposed evaluation certificate on these families; it does not decide Conjecture 4 in general.
