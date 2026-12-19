REPORT:

**No counterexample exists for \(n\le150\).** All 11,026 interior pairs had strictly positive integer gap \(G_{n,k}=P_{n,k}^2-P_{n,k-1}P_{n,k+1}\). The endpoint gaps are 1. This rules out the hypothesis in the tested range but does not settle Chen’s conjecture for larger \(n\).

The unique closest pair was **\((150,90)\)**. The row minimum of \(G_{n,k}/P_{n,k}^2\) decreased strictly with \(n\), from \(15/16\) at \((3,2)\) to a value in \([0.038693334,\,0.038693335)\) at \((150,90)\). The latter minimum has the exact value
\[
1-\frac{U_{61}U_{59}}{U_{60}^2},\qquad
U_r=\sum_{j=0}^{r}(-1)^{r-j}j!\binom{150}{j}^{\!2}\binom{299-2j}{r-j}.
\]
This gives a short way to reproduce the closest comparison: by the paper’s Lemma 3.7, \(U_{61},U_{60},U_{59}\) are exactly \(P_{150,89},P_{150,90},P_{150,91}\), respectively.

For the full search, I used the degree-300 Toda recurrence, took adjacent differences to obtain exact-length counts, and ranked the ratios as exact fractions. Every row summed to \(n!\), and direct permutation enumeration agreed through \(n=8\).

**Unique minimizing \(k\) in each row**, in increasing order of \(n\) (rows 1 and 2 have no interior index):

| \(n\) | Minimizing \(k\), one per row |
|---|---|
| 3–22 | 2 3 4 4 5 6 6 7 8 8 9 10 10 11 11 12 13 13 14 14 |
| 23–42 | 15 16 16 17 18 18 19 19 20 20 21 22 22 23 23 24 25 25 26 26 |
| 43–62 | 27 28 28 29 29 30 31 31 32 32 33 34 34 35 35 36 36 37 38 38 |
| 63–82 | 39 39 40 41 41 42 42 43 44 44 45 45 46 47 47 48 48 49 49 50 |
| 83–102 | 51 51 52 52 53 54 54 55 55 56 56 57 58 58 59 59 60 61 61 62 |
| 103–122 | 62 63 64 64 65 65 66 66 67 68 68 69 69 70 71 71 72 72 73 74 |
| 123–142 | 74 75 75 76 76 77 78 78 79 79 80 81 81 82 82 83 84 84 85 85 |
| 143–150 | 86 86 87 88 88 89 89 90 |
