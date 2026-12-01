REPORT:

**No counterexample among the 14 matroids.** Every dual Chow polynomial \(H^*\) tested is square-free and has only strictly negative roots. Thirteen cases have 12 such roots; the exception is the binary deletion of the triangle \(v02\), which has 11. Thus Conjecture 7.3 holds for this entire test family, without settling the general case.

**Exact root certificate.** For each \(P\in\{H^*,G\}\), let \(R=P/\gcd(P,P')\). In all 14 cases, \(\deg R=\deg P\), and the Sturm variations at \((-\infty,0,+\infty)\) were \((\deg P,0,0)\). For \(H^*\), the degrees were 12 and 11 as above; for \(G\), they were respectively 6 and 5. All constant terms were positive, so zero was not a root.

The table gives the exact polynomials in the form \(H^*(x)=\sum_j g_j x^j(1+x)^{r-1-2j}\). An omitted edge \(ij\) means deleting the new triangle \(vij\); \(A\) denotes **any one** of \(01,0\infty,12,2\infty\).

| Field | Omitted edge | Rank \(r\) | Flats | \((g_0,g_1,\ldots)\) |
|---|---|---:|---:|---|
| \(\mathbb F_2\) | none | 13 | 37584 | 79, 433245, 59281837, 1221714272, 5633636488, 5567821577, 565770550 |
| \(\mathbb F_2\) | \(A\) | 13 | 24368 | 27, 167689, 24306946, 521091568, 2479520755, 2516945111, 261869614 |
| \(\mathbb F_2\) | \(02\) | 12 | 18792 | 79, 215985, 18666860, 247962822, 681091917, 307490329 |
| \(\mathbb F_2\) | \(1\infty\) | 13 | 29420 | 43, 270949, 38619012, 815009703, 3823755707, 3832040947, 394024969 |
| \(\mathbb F_3\) | none | 13 | 37828 | 96, 543067, 75955429, 1588929056, 7405697894, 7376777870, 753934137 |
| \(\mathbb F_3\) | \(A\) | 13 | 24547 | 35, 224642, 33329825, 725603022, 3489940792, 3570420562, 373650941 |
| \(\mathbb F_3\) | \(02\) | 13 | 18944 | 9, 53032, 7864447, 174113318, 855415568, 894811904, 95729920 |
| \(\mathbb F_3\) | \(1\infty\) | 13 | 29636 | 52, 337520, 49128012, 1050731674, 4973090222, 5012711584, 517312787 |

Subset ranks from modular elimination agreed with the projected-boundary rank oracle on every subset. After extracting flats by the one-element rank-increase test, Propositions 4.6–4.7 and direct kernel inversion from Definition 3.1 gave identical \(H^*\) coefficients in every case.

The intended characteristic dependence did occur: the ten old triangles form a rank-9 circuit over \(\mathbb F_2\) and are independent of rank 10 over \(\mathbb F_3\). They remain a flat of corank at least three throughout. In particular, \(v02\) is a coloop in the full binary configuration but not in the ternary one. This changes even the degree of \(H^*\) after deletion, but produces no nonreal pair.
