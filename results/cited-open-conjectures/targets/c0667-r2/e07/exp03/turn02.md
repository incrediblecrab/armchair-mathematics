REPORT:

**No counterexample occurs in the specified family.** Across all 2,550 tuples at orders 27–71, the smallest ratio to the best same-order comet satisfies
\[
5999.805078 < \frac{g(T)}{g(C(5,17))} < 5999.805079.
\]
The unique closest tuple is \((k,s,i,j,L)=(3,7,2,3,2)\): take two copies of \(C(3,7)\) and join spine site 2 of the first to site 3 of the second through one new vertex, numbering both spines from 0. This gives order 27. Every other tuple has ratio greater than \(8271.891439\).

**Exact root certificate.** Each entry \(a_r\) below gives the strict bracket \(a_r<D\lambda_r<a_r+2\).

| Tree | \(D\) | \(a_1\) | \(a_2\) |
|---|---:|---:|---:|
| Joined tree | \(2^{46}\) | 160279099334511 | 151219696831519 |
| \(C(5,17)\) | \(2^{120}\) | 3323084248896382947172663330629339359 | 3323055726757296373131016653024924433 |

Exact integer inertia counted \(r\) eigenvalues above each lower endpoint and \(r-1\) above its upper endpoint, so both roots in each row are simple. The computation retained the full bridge determinant without cancelling shared factors and isolated the leading pair for all 1,091 legal same-order comet parameters. Subtracting the brackets and dividing gives the ratio bound above.

For each of the 150 fixed choices of \((k,s,i,j)\), **every increase of \(L\) by one worsened the ratio**: all 2,400 successive comparisons were strict. This rules out the tested four-mode construction, not a counterexample elsewhere.
