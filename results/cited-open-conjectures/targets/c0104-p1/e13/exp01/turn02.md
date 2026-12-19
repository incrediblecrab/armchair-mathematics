REPORT:

**None of the 645 prescribed minors has a negative coefficient.** Across all five ranks, 3,940,741 coefficients were positive and 1,766,539 were zero, counting every degree-\(S\) monomial once per minor, where \(S=\sum I+\sum J\).

| Rank | Minors | Positive coefficients | Zero coefficients |
|---:|---:|---:|---:|
| 8 | 56 | 117,187 | 53,473 |
| 9 | 84 | 263,718 | 119,952 |
| 10 | 120 | 547,176 | 247,464 |
| 11 | 165 | 1,062,195 | 476,925 |
| 12 | 220 | 1,950,465 | 868,725 |

The support followed the same rule in every minor: for every \(0\le p\le S-k\), the coefficient of \(x^k a^{S-k-p}b^p\) was **strictly positive** if \(r-\mathbf1_{0\in J}\le k\le\sum J\), and zero otherwise. For example, at rank 8, deleting \((0,1,2)\) gives \(I=(0,\ldots,7)\), \(J=(3,4,5,6,7,8,10,13)\), and
\[
[x^{32}a^{47}b^5]\det[P_{i+j}]_{i\in I,j\in J}
=8385295473475835615631710091679142488036107386880.
\]

The computation used (8.1) at \(a=1\), formed the signed Sylvester quotients, and recovered the integer coefficients by finite-field interpolation and signed CRT. The combined modulus exceeded twice a permanent bound on every coefficient’s absolute value; homogeneity restored the unique \(a\)-exponent. Thus **this family is ruled out as a source of a counterexample**. The result supports joint positivity but does not prove Conjecture 8.1.
