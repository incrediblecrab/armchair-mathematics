REPORT:

Every unprotected interior site improved strictly: **413,854 gains checked across 173 complete rows, with no gain at or below 1.** All rows were initially strictly log-concave, stayed positive on their support, and reached the whole-row \(8/3\) certificate. This proves \(\infty\)-log-concavity for the tested rows, not for arbitrary \(n\).

| Rows \(n\) | Gains checked | First certification depth | Minimum-gain site \((n,k,j)\) | \(\lfloor 10^{15}G_{\min}\rfloor\) |
|---|---:|---|---|---:|
| 342–512 | 402,337 | 6 for 40 rows; 7 for 131 | \((512,511,0)\) | 2007850618048278 |
| 729 | 4,488 | 7 | \((729,58,0)\) | 2001247237524976 |
| 1024 | 7,029 | 8 | \((1024,68,0)\) | 1994192317603295 |

The global minimum moved away from the right edge and **fell below 2, but not below 1**. Its exact value can be rebuilt from five counts: set \(A_i=P_{1024,i}\) for \(66\le i\le70\) and \(B_i=A_i^2-A_{i-1}A_{i+1}\). Then
\[
G_{\min}=\frac{A_{67}A_{69}(B_{68}^2-B_{67}B_{69})}{B_{67}B_{68}B_{69}},
\qquad 1.994192317603295\le G_{\min}<1.994192317603296.
\]

I computed complete rows by exact Toda coefficient extraction and checked each row sum against \(n!\). Outward-rounded integer bounds on \(1/R\) and exact cross-products determined the gain minima; no interior ratio equaled 1. Certification is permanent because a whole-row lower bound \(R\ge8/3\) gives \(R_{\mathrm{next}}\ge(8/3-1)^2=25/9>8/3\). The strict-improvement hypothesis survives this scan; there is no candidate counterexample to Conjecture 1.2.
