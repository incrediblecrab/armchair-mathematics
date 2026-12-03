I don’t know a pre-paper counterexample to the shifted-skew conjecture. The four-leaf star is a useful **negative control**, not a counterexample: a shifted skew diagram is order-convex in the shifted triangle, so a cell has at most two lower covers, its north and west neighbors. Four incomparable minima can occur, but the cells between them and the maximum cannot be discarded.

These classical techniques give exact tests for the proposed families:

1. **All three families: testing linear coefficients is enough globally.** In the incidence algebra of strict partitions contained in a fixed outer shape, let \(Z_{\alpha,\beta}=\mathbf1_{\alpha\subseteq\beta}\) and \(L=\log Z\). Multichains of order ideals encode fillings with labels \(1,\ldots,t\), so
   \[
   \Omega_{\lambda/\mu}(t)=(Z^t)_{\mu,\lambda},
   \qquad [t^m]\Omega_{\lambda/\mu}(t)=\frac{(L^m)_{\mu,\lambda}}{m!}.
   \]
   Consequently, **if any coefficient is negative, some subinterval already has a negative linear coefficient**: a negative entry of \(L^m\) requires a negative factor \(L_{\alpha,\beta}\) in at least one contributing product. This is a deduction from classical incidence algebra, not a positivity theorem. It makes scanning *all* inner and outer boundaries in a computed interval more valuable than testing only its designated endpoint.

2. **Four-minimum family: use Stanley’s \(P\)-partition expansion as an independent certificate.** Naturally label the \(d\) cells and let \(e_j\) count linear extensions with \(j\) descents. Expanding the order polynomial in \(\binom{t+d-1-j}{d}\) gives
   \[
   [t]\Omega(t)=\frac1d\sum_{j=0}^{d-1}\frac{(-1)^j e_j}{\binom{d-1}{j}}.
   \]
   For hypothesis 1, give the unique maximum label \(d\). Appending it creates no descent, so the \(e_j\) can be computed **on the corner-deleted shape** by an ideal DP that tracks the last cell. As a calibration, the four-leaf star gives \(e=(1,11,11,1)\) and exactly \(-1/30\).

3. **Two-row redistribution: a Gessel–Viennot determinant isolates the tail.** Cut after column 9 and fix the entries \(x\le y\) in rows 1 and 2 of that column. Put \(p=s-a,\ q=a\). With labels \(1,\ldots,t\), the exact number of tail completions is
   \[
   \binom{t-x+p}{p}\binom{t-y+q}{q}
   -\binom{t-y+p}{p+1}\binom{t-x+q}{q-1},
   \]
   with the second term zero for \(q=0\). Adding one to every lower-row entry turns weak columns into strict columns; the expression is then the two-path nonintersection determinant. Thus one histogram of \((x,y)\) for the **fixed core** at each \(t\) serves every \((s,a)\). This gives an independent check on the five-coordinate prefix sums.

4. **Rank bands: use reciprocity for reconstruction and symmetric plane partitions for a control.** Stanley’s order reciprocity gives the proposed reflection: adding the zero-based rank to each entry bijects weak fillings in \([t]\) with strict fillings in \([t+w-1]\). After removing \(t(t+1)\cdots(t+w-1)\), interpolate in \(u=t(t+w-1)\), first dividing by \(2t+w-1\) if \(d-w\) is odd. To check the shifted-diagonal row sweep independently, run it on the full shifted staircase \((n,n-1,\ldots,1)\): reflection across the diagonal gives symmetric plane partitions, whose classical bounded product is \(\prod_{1\le i\le j\le n}(t+i+j-2)/(i+j-1)\). That product certifies positivity for the staircase control, **not** for its skew bands.
