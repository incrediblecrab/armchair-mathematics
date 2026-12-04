REPORT: Neither `answer_P` nor `answer_notP` was proved. Two conditional estimates compiled without `sorry`. On \([a,b]\) with \(b<T\), write \(r(t)=T-t\). Suppose \(q''=-Hq\) and \(A'=H\), with \(A\) symmetric. Set \(E(t)=\|q(t)\|^2+r(t)^2\|q'(t)+A(t)q(t)\|^2\).

`jacobi_logarithmic_pressure_primitive_bound` proves \(r(b)E(b)\le r(a)E(a)\exp(\int_a^b r(t)\|A(t)\|^2\,dt)\) for continuous \(A\). `jacobi_subcritical_of_pressure_primitive` proves that if \(r(t)^2\|A(t)\|^2\le 11/10\) throughout the interval, then
\[
r(b)^{19/10}\|q(b)\|^2\le \tfrac75\,r(a)^{19/10}E(a).
\]
Applied uniformly to material vorticity paths with bounded starting energy \(E(a)\), the second estimate would give \(\|\omega(t)\|_\infty\lesssim (T-t)^{-19/20}\), integrable in time as required for Beale–Kato–Majda continuation.

**Remaining gap:** Neither pressure bound was derived from arbitrary admissible Euler data. A next target is to take \(A(t)=\int_a^t\nabla^2p(X(s),s)\,ds\) along each material path and use the material velocity-gradient equation to retain cancellations in this integral. For the first lemma it would suffice to prove \(\int_a^b r(t)\|A(t)\|^2\,dt\le C+\theta\log(r(a)/r(b))\), uniformly over paths and \(b<T\), with \(\theta<1\). This would give the integrable growth exponent \((1+\theta)/2\) without a pointwise smallness assumption.
