REPORT:

**No counterexample occurs in the full/single-lift/double-lift family with every projected direction retained.** Exhausting the lift offsets and fiber lines gave 186 distinct gamma quartics. Every one has four distinct negative roots, so every corresponding dual Chow polynomial has eight distinct negative roots.

Up to exchanging the two dimension-two wings, the search covered:

| Lifts per direction in \(A,B,C\) | Assignments | Symmetry representatives | Distinct quartics |
|---|---:|---:|---:|
| \(1,2,4\) | 13,824 | 12 | 12 |
| \(4,2,1\) | 3,538,944 | 53 | 53 |
| \(4,1,2\) | 17,915,904 | 123 | 121 |

I counted flags by matching weak local chains along their common trace in \(D\), then applied flag inclusion–exclusion and Theorem 4.9. The symmetry reduction used a **single simultaneous** basis change on \(D\), preserving the distinction between aligned and misaligned fiber lines.

**Exact certificate.** Every square-free Sturm chain gave \(V(-\infty)=4\) and \(V(0)=0\). Moreover, across all 186 quartics \(G\), the coordinatewise minima were
\[
\min\bigl([t^4]G,\;-G(-1),\;16G(-1/2),\;-65536G(-1/16),\;G(0)\bigr)
=(1486917,\;3200198,\;346899,\;465958283,\;4096).
\]
Thus every quartic has one root in each interval cut out by \(-\infty,-1,-1/2,-1/16,0\). Each such root \(t<0\) gives two distinct negative reciprocal roots of \(H^*\), since they solve \(x^2+(2-1/t)x+1=0\).

For a reproducible example, take the binary columns
\[
\{1,2,3,\;4,8,12,\;16,17,32,33,48,49\}
\;\cup\;\{64w+d:1\le w\le7,\ 0\le d\le3\}.
\]
Its gamma coefficients in ascending order are \((16384,1696000,17419756,28083006,3960090)\).

Changing fiber alignment changes the polynomial, but never moves a root across any of the three common separators. This rules out the tested mechanism for these fiber sizes; it supports, but does not settle, Conjecture 7.3.
