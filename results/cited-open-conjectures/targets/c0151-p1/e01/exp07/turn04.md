REPORT:
**No counterexample exists in the specified prime-order two-band family.** The exact computation certified
\[
R:=\frac{s^+}{p^2(1-1/\omega)^2}\le \frac{99}{100}<1
\]
for every admissible prime and both bands. This rules out the hypothesis, not a counterexample among other graphs.

For \(p\le83\), exhaustive cyclic-gap clique tests and rational Fourier enclosures gave \(R<4/5\) for all **159,778** parameter choices, including **67,295** with \(\omega=3\). The largest certified upper endpoint was \(83524683897/105226698752\), at \(p=7\), \(S=\{\pm1,\pm3\}\). This graph is the complement of a 7-cycle, so \(\omega=3\); its exact positive square sum is \(16+2(2\cos(\pi/7)-1)^2\), below the threshold \(196/9\).

For **all \(p\ge89\)**, not just sampled primes, the computation covered the normalized band endpoints with **18,236 certified boxes**. Each box supplied a clique lower bound \(k\), either from an edge or from grid vertices whose rounded pairwise differences stay in the bands. Using \(\operatorname{tr}(A^2)=p|S|\), the computation bounded \(s^+/p^2\) above by starting at \(|S|/p\) and subtracting certified negative Fourier mass from modes \(1\) through \(12\). Every box satisfied \(s^+/p^2\le(99/100)(1-1/k)^2\). Since \(k\le\omega\), this proves the claimed margin throughout the remaining orders.
