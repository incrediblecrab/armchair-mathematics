REPORT:

Neither `answer_P` nor `answer_notP` is proved. The dyadic obstruction does follow from the research log’s restart criterion: **at every sufficiently late time before a finite breakdown, \(\sum_{j\ge0}a_j^2>\nu^2/96\)**. If \(\chi(v(t))\le B\), some shell at that time has actual weighted mass **strictly greater than \(\nu^2/(384B)\)**. These are necessary conditions for breakdown of the maximal Fourier mild branch, not assertions about arbitrary `NSGlobalSol` witnesses.

**Heat estimate.** Fix a time \(t<T\) on the branch and write \(s=T-t\), \(h=2s\). With \(0<M=\sup_{t<T}\|v(t)\|_2<\infty\), take
\[
R=\left(\frac{3\pi^2\nu}{128sM^2}\right)^{1/3},\qquad
r_j=2^jR,\qquad A_j=\{\xi:r_j<|\xi|\le 2r_j\}.
\]
Put \(m_j=\int_{A_j}|\widehat v(\xi,t)|\,d\xi\) and \(a_j=m_j/r_j\). The squared high-frequency restart cost is
\[
H^2=\int_0^h\left(\int_{|\xi|>R}e^{-\nu\tau|\xi|^2}|\widehat v(\xi,t)|\,d\xi\right)^2d\tau.
\]
The inner integral is at most \(\sum_j r_ja_j e^{-\nu\tau r_j^2}\). All terms are nonnegative, so Tonelli allows us to square, integrate term by term, and bound each time integral by its value on \([0,\infty)\). The resulting coefficient of \(a_ja_k\) is
\[
\frac{r_jr_k}{\nu(r_j^2+r_k^2)}
\le \frac{\min(r_j,r_k)}{\nu\max(r_j,r_k)}
=\frac{2^{-|j-k|}}{\nu}.
\]
The kernel is symmetric and its \(j\)-th row sums to \(1+\sum_{d=1}^j2^{-d}+\sum_{d=1}^\infty2^{-d}=3-2^{-j}\). Applying \(2a_ja_k\le a_j^2+a_k^2\) therefore gives
\[
H^2\le\frac{3}{\nu}\sum_{j\ge0}a_j^2.
\]
No uniform weighted-mass bound was used. At each pre-breakdown time the series is finite, since \(\sum_j a_j\le W(v(t))/R<\infty\).

**Restart threshold.** Write \(d=\sqrt{2\nu}\). The log’s low-frequency cost at this cutoff is exactly \(d/16\); its force cost is at most \(h^{3/2}F/\sqrt3<d/16\) for all sufficiently late \(t\). If \(H\le d/8\), the total linear cost is strictly below \(d/4\), so the log’s contraction restarts the same branch through \(t+h=T+s>T\). Thus \(H>d/8\), giving
\[
\frac{\nu}{32}<H^2\le\frac3\nu\sum_j a_j^2.
\]

For the shell conclusion, let \(b_j=\int_{A_j}|\widehat v(\xi,t)|/|\xi|\,d\xi\). On \(A_j\), \(a_j/2\le b_j\le a_j\). Only the high-frequency bound \(\sum_j b_j\le B\) is needed; in particular \(\chi(v(t))\le B\) suffices. If every \(b_j\le c=\nu^2/(384B)\), with \(B>0\), then
\[
\sum_j a_j^2\le4\sum_j b_j^2\le4c\sum_j b_j\le\nu^2/96,
\]
a contradiction. Without a uniform \(B\), the square-sum alone gives no uniform single-shell lower bound: \(N\) equal coefficients of size \(A/\sqrt N\) have square-sum \(A^2\) and maximum tending to zero.

**Why this does not settle \(P\).** The energy-compatible scaling test from the log also passes the stronger obstruction. For \(v(x,t)=\lambda U(\lambda x)\), \(\lambda=s^{-1/2}\), with \(\widehat U\) supported on \(1<|\xi|<2\), one has \(R/\lambda\to0\). The Fourier support then meets at most two shells and \(\sum_j b_j=\chi(U)\) by change of variables. Hence \(\sum_j a_j^2\ge\chi(U)^2/2\), which amplitude scaling makes larger than the threshold. Meanwhile \(\|v\|_2^2=\lambda^{-1}\|U\|_2^2\) stays bounded and \(\|\nabla v\|_2^2=\lambda\|\nabla U\|_2^2\) is time-integrable. This is not a PDE solution. It shows why the line yields a continuation criterion but not a contradiction from the reported energy controls.

**Lean status.** No submitted file compiled cleanly. The exact proofs of `finite_heat_bound` (turn 2), `late_square_sum` (turn 3), `integrated_finite` and `bounded_mass_shell` (turn 4), and `infinite_heat_bound_of_finite` (turn 5) produced no errors in those declarations. The final assembly in turn 7 stopped at `spectral_heat_bound`: `fun_prop` did not unfold the partially applied `heatAtom` in its continuity goal. Independently, every run failed in the supplied library at `eLpNorm_mono_ae hmajor`; the reported signature requires `eLpNorm_mono_ae hfmeas hmajor`. Exposing the exponential with `change Continuous (fun x : ℝ => (r j * a j) * Real.exp (-(ν * (r j)^2 * x)))` before `fun_prop` is a candidate repair for the assembly error, not a verified build.
