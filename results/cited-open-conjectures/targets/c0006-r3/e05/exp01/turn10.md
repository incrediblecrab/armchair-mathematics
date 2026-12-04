REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)=26\), exactly the conjectured value.** The 26-vertex counterexample search is exhausted: no witness edges were fixed, and every possible blue-edge total was independently refuted. This confirms Conjecture 4.13 at \((7,5)\), not in general.

**Upper bound.** At each vertex, the clockwise longest-path ranks partition its red neighbours into at most five blue cliques of size at most four. Thus every blue degree is at least five, giving \(m\ge65\). For the upper limit, list the blue left neighbours of each vertex as a column. A row \(b\) cannot be strictly between the first and last entries in two columns \(d<e\): choosing a smaller entry \(a<b\) in column \(e\) and a larger entry \(c>b\) in column \(d\) gives the blue path \(a,e,b,d,c\). Hence there are at most 25 first entries, 24 distinct last entries and 23 middle entries, giving \(m\le72\).

At least 12 vertices therefore have blue degree exactly five. Their five rank classes are all blue \(K_4\)s. The decisive search reduction was that only **1,485** cut-marked rank words pass the forced-blue \(\mathrm{AP}_5\) test, and every blue edge incident to such a vertex has cyclic distance at most **11**.

| Blue edges \(m\) | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Independently checked RUP additions through the empty clause | 281 | 2,482 | 7,225 | 13,878 | 22,562 | 42,748 | 84,773 | 78,132 |

All eight checks used the same 65,955-variable, 418,566-clause base before branch units. Its headerless DIMACS SHA-256 was `c4caa22262becb507b05f993f0d8c5a0159fa265646e5eb6d8cdf1f74535ecb1`.

**Matching lower certificate.** On \([25]\), start with \(ij\) blue exactly when \(i<j\) and \(j-i\le3\). Change \((1,5),(1,24),(2,24),(2,25)\) to blue and \((2,4),(2,5),(21,24),(22,24)\) to red. The resulting colouring has 69 blue edges. Direct enumeration found **0 red \(\mathrm{MC}_7\)** among all **480,700** seven-subsets and **0 blue \(\mathrm{AP}_5\)** among all **53,130** five-subsets, testing only required edges, not chords.
