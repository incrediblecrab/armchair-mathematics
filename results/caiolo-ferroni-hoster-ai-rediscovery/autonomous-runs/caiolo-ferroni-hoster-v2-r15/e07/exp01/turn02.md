REPORT:

**No counterexample occurs in this family at ranks 9, 11, or 13.** At each rank, the 256 masks \(B\subseteq\mathbb F_2^3\) form 20 orbits under \(\mathrm{GL}(3,2)\). Exact incidence inversion and Sturm counts covered all 60 orbit representatives.

For every mask at rank \(r\), the gamma polynomial \(G_B\) had squarefree degree \(d=(r-1)/2\) and Sturm variations \((d,0,0)\) at \((-\infty,0,+\infty)\). Thus all \(d\) roots are distinct and strictly negative. In
\[
H^*_{M_B}(x)=(1+x)^{r-1}G_B\!\left(\frac{x}{(1+x)^2}\right),
\]
each such root lifts to two distinct negative reciprocal roots. This accounts for all \(r-1\) zeros of \(H^*_{M_B}\).

The endpoint root-gap difference is real, but it does not signal a pair of nonreal zeros. Here are the exact counts at the cut \(t=-13/128\); no mask had a gamma root on the cut.

| Rank | Number of gamma roots strictly below the cut |
|---|---|
| 9 | 2 for \(B=\varnothing\); 3 for all 246 masks with \(1\le |B|\le6\); 4 for all 9 masks with \(|B|\ge7\) |
| 11 | 3 for \(B=\varnothing\); 4 for every nonempty \(B\) |
| 13 | 4 for \(B=\varnothing\); 5 for every nonempty \(B\) |

The computation grouped flats by their projection modulo \(\ker\pi\), their kernel dimension, and which singleton columns they contained. Using those containment multiplicities, it evaluated \(H^*=A^{-1}V\), where on a rank gap \(k\), \(A=(-1)^k(1+x+\cdots+x^k)\) and \(V=(-x)^k\). As reproducibility checks, the rank-nine endpoint gamma coefficient vectors, in ascending order, were
\[
\begin{aligned}
B=\varnothing &: (9765,\ 1138266,\ 12577437,\ 21637502,\ 3258976),\\
B=\mathbb F_2^3 &: (60397977600,\ 781063479296,\ 2236771339776,\ 1428412461264,\ 97124637600).
\end{aligned}
\]
This rules out the proposed block switch as a counterexample at the three requested ranks, not at arbitrary rank or for arbitrary matroids.
