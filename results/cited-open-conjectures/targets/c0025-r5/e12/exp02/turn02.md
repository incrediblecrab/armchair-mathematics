REPORT:

Neither unordered-frame action is a counterexample. The exact derangement proportion increases from \(31/80\) to \(2819/5280\); both exceed \(89/325\). This excludes the two proposed actions without settling Question 2.24.

| \(G\) | Nonsingular lines | Unordered frames | \(|G|\) | Derangements \(D\) | \(\delta(G)\) | \(325D-89|G|\) |
|---|---:|---:|---:|---:|---:|---:|
| \(\mathrm{PSU}_4(2)\) | 40 | 40 | 25,920 | 10,044 | \(31/80\) | \(+957,420\) |
| \(\mathrm{PSU}_5(2)\) | 176 | 1,408 | 13,685,760 | 7,306,848 | \(2819/5280\) | \(+1,156,692,960\) |

**Exact certificate.** Over \(\mathbb F_4\), normalize each nonsingular line by setting its first nonzero coordinate to \(1\), then enumerate the sets \(F\) of \(n\) mutually perpendicular lines. These frames form one orbit: rescaling one basis vector adjusts the determinant without changing the frame. For each class representative \(A\), the test was whether \(A(F)=F\) for any enumerated frame, allowing \(A\) to permute its lines. Counting commuting determinant-one basis changes gave each centralizer order and hence each class size. The sizes of the 20 and 47 distinct classes, respectively, summed to the full group orders.

The classes fixing **no** frame were as follows, grouped by element order; \(2\times s\) means two classes of size \(s\).

| Order | \(\mathrm{PSU}_4(2)\) class sizes | \(\mathrm{PSU}_5(2)\) class sizes |
|---:|---:|---:|
| 4 | 540 | 11,880; 35,640 |
| 5 | 5,184 | — |
| 8 | — | 855,360 |
| 11 | — | \(2\times1,244,160\) |
| 12 | \(2\times2,160\) | \(2\times95,040;\ 2\times190,080;\ 380,160;\ 2\times570,240\) |
| 15 | — | \(2\times912,384\) |

The absent-prime test therefore understated the derangement mass in both cases. Beyond the forced \(1/5\) in dimension four, the remaining mass was \(3/16>24/325\). Beyond the forced \(2/11\) in dimension five, it was \(169/480>329/3575\); the order-11 and order-15 classes alone already contribute \(2/11+2/15=52/165>89/325\).
