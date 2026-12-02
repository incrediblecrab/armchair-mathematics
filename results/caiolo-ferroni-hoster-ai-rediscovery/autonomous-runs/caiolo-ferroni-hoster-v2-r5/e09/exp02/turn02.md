REPORT:

**No counterexample.** All 36 ternary quadratic restrictions have a dual Chow polynomial with \(n-1\) **distinct, strictly negative** zeros. This exhausts the proposed family for \(n=7,8,9\); it supports Conjecture 7.3 but does not prove it in general.

The root certificates are uniform within each rank. In the table, the cuts are listed from \(-\infty\) toward \(0\). Every \(G\) has strictly alternating signs at those cuts and the two endpoints, so there is exactly one root in each intervening interval.

| \(n\) | Cases | \(\deg G=\deg G_{\rm sf}\) | Sturm \(V(-\infty)-V(0)\) for \(G_{\rm sf}\) | Common cuts |
|---:|---:|---:|---:|---|
| 7 | 12 | 3 | \(3-0=3\) | \(-2,-1/2\) |
| 8 | 12 | 3 | \(3-0=3\) | \(-1,-1/2\) |
| 9 | 12 | 4 | \(4-0=4\) | \(-3,-1,-1/2\) |

Indeed, each negative root \(t\) of \(G\) gives two distinct negative reciprocal roots of \(H^*\) through \(tx^2+(2t-1)x+t=0\). Rank 8 has one additional simple root at \(-1\), from the factor \((1+x)^{n-1-2\deg G}\).

**Exact \(G\)-coefficients**, in ascending order, are below. Only one representative of \((a,C)\sim((-1)^n a,-C)\) is listed; the computation checked equality for every omitted partner. Here \(+\) and \(-\) denote the field values \(1\) and \(-1\).

| \(n\) | \(a\) | \(C\) | \(G\), ascending |
|---:|:---:|---|---|
| 7 | − | \(\{0\}\) | 1305750537, 7442859879, 7328891934, 678000960 |
| 7 | − | \(\{0,+\}\) | 5423886846, 21294420966, 16065078624, 1232461440 |
| 7 | − | \(\{0,-\}\) | 5036466357, 20078389188, 15333440616, 1185125760 |
| 7 | − | \(\{+\}\) | 1180823994, 6543825372, 6128913420, 540308160 |
| 7 | − | \(\{+,-\}\) | 5451472935, 21787202196, 16988114448, 1368743040 |
| 7 | − | \(\{-\}\) | 978917589, 5710488186, 5488408692, 493147200 |
| 8 | − | \(\{0\}\) | 2719691832780, 17838491255991, 25157707421958, 6225282290880 |
| 8 | − | \(\{0,+\}\) | 11297181459240, 53750620465056, 59391381076632, 12281047846272 |
| 8 | − | \(\{+\}\) | 2474259205950, 15933999036897, 21699928836990, 5160179601792 |
| 8 | − | \(\{+,-\}\) | 12152986351659, 57870888643512, 64699753128912, 13730087206656 |
| 8 | + | \(\{0\}\) | 3002121369261, 19344183372756, 26996845339224, 6637564535040 |
| 8 | + | \(\{0,+\}\) | 11579610995721, 54746329109976, 60112656287424, 12362873633280 |
| 8 | + | \(\{+\}\) | 2238192690201, 14638255606296, 20045183525184, 4778942960640 |
| 8 | + | \(\{+,-\}\) | 11680853320161, 56125776131496, 63354589581024, 13568031175680 |
| 9 | − | \(\{0\}\) | 18758969813068020, 136795123475225082, 249605609596510752, 110032478032641408, 5431103547609600 |
| 9 | − | \(\{0,+\}\) | 74120807554073640, 410547899433799422, 599964693875602992, 222688071330311808, 9616352978534400 |
| 9 | − | \(\{0,-\}\) | 75973827742925481, 419254895734733718, 610583948816672016, 226021992871045248, 9742686921676800 |
| 9 | − | \(\{+\}\) | 14970722765308920, 109794638812791222, 197199170938961712, 84612201196134528, 4070424806784000 |
| 9 | − | \(\{+,-\}\) | 78167789655629841, 435317938484593878, 644781581303522256, 245117800381390848, 10955128772044800 |
| 9 | − | \(\{-\}\) | 15935757205501881, 115298616928581918, 205390872406258416, 87639234256971648, 4196242976486400 |

The incidence computation counted hyperplane chains through **all** restricted-form types and divided by the full flag count of the quotient before testing whether the retained points spanned each endpoint. Theorem 4.9 applied to those flat incidences and the independent \(B^{-1}Z\) inversion agreed coefficient by coefficient in all 36 cases.
