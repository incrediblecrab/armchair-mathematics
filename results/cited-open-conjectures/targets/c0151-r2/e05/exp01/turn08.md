REPORT:

**The calibrated edge-witness hypothesis is false. The graph that defeats it is not a counterexample to (3).** Take \(G=K_{1,1,2,2}\): partition six vertices into independent sets of sizes \(1,1,2,2\) and include every edge between distinct parts. Then \(m=13\), \(\delta=13/18>9/16\), and \(\omega=4\).

Pattern \(00\) never occurs around an edge of \(G\). On the remaining patterns \(01,10,11\), swap invariance and \(K(1,1,2)^\top=0\) force the kernel to have the form \(a uu^\top+bvv^\top\), where \(u=(1,-1,0)^\top\) and \(v=(1,1,-1)^\top\). The diagonal calibration gives \(a=3/2-2b\), so positive semidefiniteness requires \(0\le b\le3/4\).

Averaging over the 13 edges and summing over all 36 ordered vertex pairs gives the exact certificate
\[
\|A+Y\|_F^2-\frac{81}{4}
=\frac{308}{169}\left(b-\frac{73}{154}\right)^2
 +\frac{9099}{52052}>0.
\]
Thus **even the best admissible kernel fails**. At its optimum, the six-draw target, computed with replacement, is \(-337/133056\). No valid flag certificate can prove it nonnegative. This was not an isolated failure: 819 of the 1,024 density-eligible sorted four-part size tuples tested with \(n\le28\) defeated every calibrated kernel.

For the paper’s inequality, the adjacency characteristic polynomial is
\[
\lambda^2(\lambda+1)(\lambda+2)(\lambda^2-3\lambda-6).
\]
There is just one positive eigenvalue, so the **actual squared slack** is
\[
\frac{81}{4}-s^+
=\frac{81}{4}-\left(\frac{3+\sqrt{33}}2\right)^2
=\frac{39-6\sqrt{33}}4>0.
\]
Calibration is the distinction: dropping it allows the graph-specific kernel \(K=(143/126)uu^\top\) on the three occurring patterns to achieve \(\|A+Y\|_F^2=425/21<81/4\) on this same graph. The calibrated proof route is therefore ruled out; neither (3) nor the unrestricted graph-specific approach is refuted.
