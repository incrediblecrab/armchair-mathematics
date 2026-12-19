REPORT:

**No counterexample found.** The even-\(n\) criterion is necessary as well as sufficient at \(k=2n-4\). Direct checks using (1) found girth \(2n\) for every even \(4\le n\le38\) over \(\mathbb F_4\), and every even \(4\le n\le30\) over \(\mathbb F_5\). The same circuits project backtracklessly to \(k=2n-5\), proving equality there too. These results favor Conjecture 1 but do not settle it in general.

**Why the test is exhaustive.** Let \(A\) be the product of the first \(n\) shears, starting upper, and \(B\) the inverse product of the remaining shears. The endpoint encoding from (1) makes closure equivalent to \(A=B\bmod z^n\). Since \(n\) is even, their leading terms occupy opposite diagonals, giving \(A-B=z^n\operatorname{diag}(s,-t)\). Equal determinants imply \(sA_{22}=tB_{11}\); evaluation at zero gives \(s=t\). Thus \(A_{11}-A_{22}=sz^n\). For first-half increments \(w_i\), the path recurrence gives
\[
(A_{11}-A_{22})/s=Q_c,\qquad
c_i=(w_iw_{i+1})^{-1}\ (i<n),\qquad c_n=-(w_nw_1)^{-1}.
\]
Conversely, given \(Q_c=z^n\), set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\). The constant coefficient equation gives exactly the required \(c_n\). Appending \(-w_1,\ldots,-w_n\) makes \(B\) the reversed first-half shear product, which swaps \(A\)'s diagonals and preserves its off-diagonals. Hence the edge closes, and every increment is nonzero.

**Exact normalized counts** (\(c_n=1\); a dash means not exhaustively counted):

| \(q\backslash n\) | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 5 | 6 | 29 | 50 | 146 | 224 | 733 | 1,236 |
| 5 | 2 | 15 | 8 | 126 | 348 | 854 | 2,240 | — |

For reproduction, enumerate each nonzero prefix \(c_1,\ldots,c_{n-3}\). Let \(r\) be minus its even-index product divided by its odd-index product. Set \(c_{n-2}=x,\ c_{n-1}=rx\) and solve \((1+r)x=-(1+\sum_{i=1}^{n-3}c_i)\), retaining **every** nonzero \(x\) when both sides vanish. Test each survivor by the path recurrence. The dependent cases matter: they contributed 508 of the 2,240 hits at \((q,n)=(5,16)\). As an independent check, at \((5,10)\) a direct midpoint search by (1) tested all 1,048,576 first-half increment words: exactly 2,016 admitted a completion, with **zero disagreements** with the weight test.

**Rebuildable certificates at the largest tested dimensions.** Exponents below denote repetition. Start at the zero edge, recover \(w\) as above, then apply \(w\) followed by \(-w\), alternating left and right color increments starting left.

| \((k,q)\) | Cyclic weights \(c\) | Exact result from (1) |
|---|---|---|
| \((72,4)\) | \((1^{24},3^2,2^6,1^6)\), with \(2=\omega,\ 3=\omega+1,\ \omega^2=\omega+1\) | Both endpoints return to zero; 38 distinct vertices per side; girth 76 |
| \((56,5)\) | \((1^{18},3,4,1^3,4,3,1^5)\) | Both endpoints return to zero; 30 distinct vertices per side; girth 60 |

The recurrence gave \(Q_c=z^{38}\) and \(z^{30}\), respectively. No exhaustive search returned zero hits.
