REPORT:

**No counterexample among the 18 Vámos superpositions.** Every rank-8 dual Chow polynomial had seven simple negative zeros, and every rank-12 polynomial had eleven. The aligned exception \(34\) gave the smallest coefficient in every position of the gamma vector at each weight pair. Even there, with both Ingleton slacks strictly negative, the roots remained separated by the same rational cuts as for the other placements.

**Exact root certificate.** Write \(H^*(t)=(1+t)^{r-1}g(t/(1+t)^2)\). The six rank-8 cases gave four distinct cubics; the twelve rank-12 cases gave six distinct quintics. Within each rank, *all* the polynomials \(g\) have the following signs at the indicated points:

| Rank | Evaluation points, in increasing order | Signs | Sturm variations at \((-\infty,0)\) |
|---|---|---|---|
| 8 | \(-\infty,-1/4,-1/32,0\) | \(-,+,-,+\) | \((3,0)\) |
| 12 | \(-\infty,-1,-1/4,-1/32,-1/512,0\) | \(-,+,-,+,-,+\) | \((5,0)\) |

The signs alone certify one root in each open interval, exhausting the degree of \(g\). Each such root \(z<0\) gives two distinct negative reciprocal roots of \(H^*\), since \(t+1/t=1/z-2<-2\). The remaining root is \(-1\), simple in both ranks.

**Exact polynomials.** I enumerated flats by the one-clone rank-increase test and applied Propositions 4.6–4.7 with subflat multiplicity \(\prod_i\binom{x_i}{y_i}\). The table gives \(H^*\) in the gamma basis above: each vector lists the coefficients of \(g\) in ascending order, with \(r=4(a+b)\). The first exception is always \(34\).

| \((a,b)\) | Second exception | Gamma vector |
|---|---|---|
| \((1,1)\) | 23, 24 | `5973, 914346, 8532986, 8533138` |
| \((1,1)\) | 25 | `5978, 915951, 8551653, 8553803` |
| \((1,1)\) | 34 | `5946, 908847, 8473616, 8468225` |
| \((1,1)\) | 35, 45 | `5984, 917333, 8567903, 8573036` |
| \((2,1)\) or \((1,2)\) | 23, 24 | `1321658, 3499334527, 280154112290, 3460037873661, 8883154996927, 3765459637399` |
| \((2,1)\) or \((1,2)\) | 34 | `1319558, 3492205771, 279503041404, 3451272916603, 8859163280046, 3754755405307` |
| \((2,1)\) | 25 | `1321904, 3500809117, 280314147231, 3462360916001, 8889793471841, 3768506145534` |
| \((1,2)\) | 25 | `1321958, 3501049571, 280339258811, 3462724377200, 8890834719957, 3768988744550` |
| \((2,1)\) | 35, 45 | `1322119, 3501668080, 280400287216, 3463595773345, 8893344382459, 3770157724760` |
| \((1,2)\) | 35, 45 | `1322153, 3501760005, 280407342753, 3463676499459, 8893529284251, 3770228264872` |

The aligned cases had the predicted slacks \((-a,-b)\). Thus the construction achieved the intended simultaneous rank defects, but changing their placement never closed a separating gap. This rules out H2 at the specified weights and supports Conjecture 7.3 without settling larger weights or other matroids.
