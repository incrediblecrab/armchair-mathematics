REPORT:

**Neither projection yields a counterexample.** For the prescribed six Alice settings, the exact maximum projected score divided by \(\beta_C\), over every number and choice of Bob settings, is \(3\sqrt5/7\) for \(W=\operatorname{diag}(6,3,2)/7\) and \(4\sqrt{10}/13\) for \(W=\operatorname{diag}(12,4,3)/13\). Both are strictly below one. In both cases a two-column CHSH matrix attains the maximum; additional Bob directions cannot improve it.

**Exact upper certificates.** Write \(W=\Delta/d\), with \(\Delta=\operatorname{diag}(a,b,c)\), and let \(U\) have the six prescribed rows in the stated order. Index the 32 signs by \(s=(1,s_2,\ldots,s_6)\), with the tail in lexicographic order, \(-1\) before \(+1\). The following integer counts \(k_s\), divided by their sum \(K\), give the certifying distributions:

```text
(6,3,2), K=1024:
20 33 0 14 14 0 10 147 39 0 4 14 0 217 0 0
0 42 32 0 8 135 39 0 8 0 8 50 8 4 0 178

(12,4,3), K=4096:
316 38 14 408 43 0 0 324 46 2 0 80 0 773 0 4
0 6 6 0 0 774 79 0 6 0 14 0 12 8 44 1099
```

For each certificate I checked the integer inequality
\[
25(a^2+b^2)\Bigl(\sum_s k_s|s^\top h|\Bigr)^2
-K^2\bigl\|\Delta(5U)^\top h\bigr\|_2^2\ \ge 0
\]
on all **3,254 chamber rays modulo sign**. The minimum was zero in both cases, with equality only on \(e_1+e_2\) and \(e_1-e_2\). To reproduce the ray set, take all signed permutations, modulo overall sign, of the sorted absolute-coordinate patterns `000011`, `001111`, `011112`, `111111`, `111113`, `111122`, `111223`. These are exactly the primitive patterns perpendicular to five independent signs: the cofactor coordinates are divisible by 16 and bounded by \(5^{5/2}<64\), so no primitive coordinate exceeds 3.

Taking square roots extends the check to each entire chamber: the sign sum is linear there, and the norm is subadditive. Thus, for arbitrary columns \(h_y=M_{\cdot y}\),
\[
\sum_y\|W^\top U^\top h_y\|_2
\le \frac{\sqrt{a^2+b^2}}d
\sum_s\frac{k_s}{K}\sum_y|s^\top h_y|
\le \frac{\sqrt{a^2+b^2}}d\,\beta_C(M).
\]

**Attainment:** take \(h_\pm=(e_1\pm e_2)/2\). Every Alice sign gives \(|s^\top h_+|+|s^\top h_-|=1\), so \(\beta_C=1\) exactly. Bob’s unit vectors \(v_\pm=(a,\pm b,0)/\sqrt{a^2+b^2}\) attain the projected score \(\sqrt{a^2+b^2}/d\). The resulting Frobenius norm is exactly **one**, not greater. This rules out the two proposed witnesses, not other \(W\) or the general inequality.
