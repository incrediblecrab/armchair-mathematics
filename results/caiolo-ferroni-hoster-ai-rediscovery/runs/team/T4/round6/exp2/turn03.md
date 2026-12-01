REPORT:

**No counterexample in H2.** For every \(7\le r\le18\) and every \(0\le k\le2^{r-1}\), the relaxed spike’s dual Chow polynomial has exactly \(r-1\) **distinct, strictly negative** zeros. This excludes all 262,092 admissible \((r,k)\) settings. The evidence supports Conjecture 7.3 but does not settle it in other ranks or families.

The exact polynomial change is particularly simple: **each relaxation adds the Eulerian polynomial \(A_r(x)\)**. Indeed, the coatom correction \(rF^*_{U_{r-1,r-1}}-F^*_{U_{r-1,r}}\) simplifies by Proposition 6.9 to
\[
1+\sum_{j=0}^{r-2}\binom rj A_j(x)(x+\cdots+x^{r-j-1})
=H^*_{U_{r,r}}(x)=A_r(x).
\]
I computed \(H^*_{r,0}\) and the fully relaxed endpoint independently by Propositions 4.6–4.7, grouping flats by their numbers of \(a\)-only, \(b\)-only, and full legs. For a parent of type \((a,b,f)\), the coefficients of \((1+u)^a(1+v)^b(1+u+v+w)^f\) count contained subsets by type; retaining flat types gives the multiplicities in the recursion. The endpoints differed by exactly \(2^{r-1}A_r\) at every rank. For example, in ascending coefficients,
\[
H^*_{7,k}=(378,22610,162015,296702,162015,22610,378)
+k(1,120,1191,2416,1191,120,1).
\]

**Exact root certificate.** The following cuts work for the gamma polynomials of **both** \(H^*_{r,0}\) and \(A_r\). Each has degree \(d=\lfloor(r-1)/2\rfloor\), positive constant and leading coefficients, and exact sign \((-1)^i\) at the \(i\)-th listed cut.

| Ranks | Common cuts, starting from zero |
|---|---|
| 7, 8 | \(-1/16,-1/2\) |
| 9, 10 | \(-1/64,-1/8,-1\) |
| 11, 12 | \(-1/256,-1/16,-1/4,-1\) |
| 13, 14 | \(-1/512,-1/32,-1/8,-3/8,-2\) |
| 15, 16 | \(-1/2048,-1/64,-1/16,-1/8,-1/2,-2\) |
| 17, 18 | \(-1/8192,-1/256,-1/32,-1/16,-1/4,-1/2,-2\) |

These strict signs persist for \(H^*_{r,0}+kA_r\) even for **every real \(k\ge0\)**. Together with the signs at zero and \(-\infty\), they force \(d\) distinct negative gamma roots. Each gives two distinct negative reciprocal Chow roots, with one additional simple root at \(-1\) for even \(r\). Exact root isolation also showed that the base and increment gamma roots strictly interlace at every tested rank: increasing \(k\) moves each gamma root toward zero without a collision.
