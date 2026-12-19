REPORT:
**No counterexample in the prescribed grid.** All 3,201 ordered tuples had strictly positive gap \(\Delta=R-\lambda_2-1\). For every tested \(k\), the unique minimum occurred at \(h=0,\ a=b=1\): two equal cliques joined by a single edge. The overall minimum, at \(k=16384\), was certified to satisfy
\[
\frac{61030500062}{10^{15}}\le \Delta\le\frac{61030500065}{10^{15}}.
\]
For the single bridge, the exact gap is
\[
\Delta=\frac{2}{k+1+\sqrt{(k+1)^2-4}}-\left(1-\sqrt{1-1/k}\right)^2\sim\frac1k.
\]

**Thinner rectangles helped at fixed cut size, but none beat the bridge.** With equal cliques, the thinner rectangle had a strictly smaller gap in all 363 consecutive aspect-ratio comparisons at fixed \(ab\). For example, at \(k=4096,\ ab=4096\), the gap fell from \((0.981,0.982)\) for \(64\times64\) to \((0.730,0.731)\) for \(2\times2048\).

Each comparison used integer square-root bounds on the seven cell-pair contributions to \(R\), and rational bisection with the four-cell quotient’s Sturm count to enclose \(\lambda_2\). The rectangular-cut hypothesis is ruled out on this grid; the conjecture itself remains unresolved.
