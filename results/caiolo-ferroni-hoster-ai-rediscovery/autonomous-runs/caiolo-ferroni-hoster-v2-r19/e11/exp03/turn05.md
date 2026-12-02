REPORT:

**No counterexample.** The three rational seeds have the predicted \(\Gamma(0)=255,256,257\), but changing the number of shared triangle-closing points from two to one to zero preserves root separation. Their dual Chow polynomials each have **11 distinct negative zeros**. All four finite-field seeds have **10 distinct negative zeros**.

Write \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). For the rational seeds, the exact ascending coefficient vector of \(\Gamma\) is
\[
(255,718377,62289787,824238938,2249203199,1007597184)
+(t-1)(1,4052,423424,6274924,18414954,8633216).
\]
For each \(t=1,2,3\), its signs at \(0,-1/75,-1/13,-1/3,-1,-\infty\) are \(+,-,+,-,+,-\). This alone certifies five distinct negative gamma roots. Each lifts to two negative reciprocal zeros of \(H^*\); the remaining zero is \(-1\).

Over \(\mathbb F_{11}\), the four requested seeds exhaust the gamma polynomials of all 100 normalized gain assignments:

| Seed \((t,s)\) | Assignments with this polynomial | Ascending gamma coefficients |
|---|---:|---|
| \((1,1)\) | 1 | \((192,261995,13801941,111022952,161055539,21811160)\) |
| \((1,2)\) | 9 | \((214,302473,16269931,132935838,195358137,26759096)\) |
| \((2,2)\) | 18 | \((204,284212,15156759,123027270,179804322,24511165)\) |
| \((2,3)\) | 72 | \((215,304481,16398355,134093488,197156747,27011846)\) |

**Exact certificate.** For the seeds I enumerated complementary sets \(Y\), computed primal rank as \(4-b(Y)\) with isolates counted as balanced, and retained \(E\setminus Y\) as a dual flat exactly when every single deletion preserved the rank of \(Y\). On this lattice I solved the incidence equation \(QH^*=R\), with \(Q_j=(-1)^j(1+x+\cdots+x^j)\) and \(R_j=(-x)^j\). All seven gamma polynomials have square-free degree five and Sturm variations **\((5,0,0)\)** at \((-\infty,0,+\infty)\).

The larger sweeps gave the same result: all **20** rational wing-overlap profiles (14 distinct gamma vectors), all **1,046,529** nonempty subset pairs of \(\mathbb F_{11}^{\times}\) on \(23,14\) with full \(12\) and unit gains on \(13,24,34\), and all **125,970** positive parallel-multiplicity assignments on the full signed \(K_4\) with \(12\le n\le20\) passed. Every tested gamma polynomial had square-free degree \(d=\lfloor(n-5)/2\rfloor\), Sturm variations \((d,0,0)\), and alternating signs starting negative at the gamma roots of the Eulerian polynomial \(A_{n-5}\), read from zero outward. **Balanced cycles changed the coefficients but never broke the common separation pattern.** This rules out the tested families as counterexamples, not a counterexample elsewhere.
