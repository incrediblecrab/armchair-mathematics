REPORT:
No counterexample: **all nine specified Thue–Morse rows have only simple negative zeros**. Exact root isolation accounts for all 423 zeros, so this rules out a collision at the tested parameters rather than merely finding no moment obstruction.

| \(k\) | \(N\) | Tested \(i\), in order | Row degrees \(d\) | Reciprocal pairs isolated per row |
|---:|---:|---|---|---|
| 5 | 80 | 13, 20, 26 | 27, 20, 14 | 13, 10, 7 |
| 6 | 160 | 26, 40, 53 | 54, 40, 27 | 27, 20, 13 |
| 7 | 320 | 53, 80, 106 | 107, 80, 54 | 53, 40, 27 |

**Exact certificate.** Starting from \(F=x\), each multiplicity \(r=1+3(\operatorname{popcount}(j)\bmod 2)\) acts by \(F\gets[u^r]F(X,Y,Z)\), with \(X=x+uYZ,\ Y=y+uXZ,\ Z=z+uXY\). For these even \(N\), the row is \([x^{2i+1}]F(x,\sqrt t,1)\). From each full row \(P=t^m(1+t)^e C((t-1)^2/t)\), exact Bernstein–Descartes bisection isolated \(m\) distinct roots of \(\beta^m C(-4/\beta)\) in \((0,1)\). Each gives \(t+1/t=2-4/\beta<-2\), hence two distinct negative reciprocal roots. This accounts for 210 pairs; the three odd-degree rows each contribute one additional simple root at \(-1\).

For example, at \((k,i)=(5,26)\), the seven disjoint intervals with endpoints
\[
(0,1),\ (1,2),\ (4,6),\ (6,8),\ (8,12),\ (14,15),\ (15,16),
\]
**all divided by 16**, each had exactly one Bernstein sign variation and contain one reduced root.

The prescribed order-eight test also passed strictly: all **414 principal minors** and all **405 Hausdorff differences** were positive. Across \(k=5,6,7\), the smallest principal minor of the localized matrix \(K\), normalized by the product of its diagonal entries on that minor, stayed in \([2^{-17},2^{-16})\) at each size. The near-\(-1\) collision hypothesis fails for these nine rows; the general conjecture remains open.
