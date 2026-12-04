REPORT: Neither `answer_P` nor `answer_notP` was proved. Three lemmas compiled without `sorry`. The strongest result toward `P` is a conditional vorticity growth bound that requires a pressure estimate only at times when the normalized vorticity is increasing.

For a nonvanishing field \(q\) satisfying \(q''=-Hq\), set \(r(t)=T-t\), \(\rho=\|q\|\), \(a=(\log\rho)'\), \(K=\rho''/\rho\), and \(Y=\log\rho+\beta\log r\). `signed_jacobi_pressure_budget` proves the identity
\[
W(b):=\int_l^b\left(rK-\frac{\beta(\beta+1)}r\right)dt
=[ra]_l^b+(2\beta+1)[Y]_l^b+\int_l^b\frac{(ra-\beta)^2}{r}\,dt.
\]
`signed_pressure_growth_on_increasing_times` proves that, for \(\beta\ge0\), if \(W(t)\le C\) at every interior time with \(r(t)a(t)>\beta\), then
\[
(2\beta+1)(Y(b)-Y(l))\le\max\{0,C+r(l)a(l)-\beta\}.
\]
Only the **endpoint** of each tested integral is restricted; the integral includes the whole path from \(l\).

Separately, `EulerGlobalSol.ballistic_packet_pressure_work` bounds signed pressure work from below by the excess of the ballistic launch test integral over its Lebesgue integral, assuming terminal packet measure is dominated by volume. It does not give the upper bound on \(W\). The fourth lemma, `jacobi_growth_of_symmetric_pressure_primitive`, did not compile.

**Remaining gap:** For arbitrary admissible data, no bound on \(W(t)\) uniform over vorticity paths and times approaching a candidate finite singular time \(T\) was established for any common \(0\le\beta<1\). With bounded starting vorticity and strain, such a bound would give \(\|\omega(t)\|_\infty\lesssim(T-t)^{-\beta}\), integrable as required by classical Beale–Kato–Majda continuation. The next target is to use the pressure Poisson equation to estimate the signed combination \(K=\|\xi'\|^2-\langle\xi,(\nabla^2p)\xi\rangle\), with \(\xi=q/\|q\|\), along those paths rather than bounding the Hessian norm separately.
