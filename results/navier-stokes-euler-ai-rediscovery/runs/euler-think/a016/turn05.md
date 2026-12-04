REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`.

`material_stretch_pressure_hessian` proves that along a material path, if \(q'=w=(D_xv)q\), then \(w'=-Hq\), where \(H=D_x^2p\) on that path. `jacobi_shifted_pressure_bound` gives a conditional growth estimate: fix \(T\), \(\beta>0\), \(L>0\), and write \(r=T-t\), \(c=L^2\beta(\beta+1)\). On any interval before \(T\) where
\[
\|cq-r^2Hq\|\le 2L\beta(\beta+1)\|q\|,
\]
the quantity \(r^{2\beta}(c\|q\|^2+r^2\|w\|^2)\) is nonincreasing.

**Remaining gap:** No such pressure estimate was established uniformly along the vorticity paths of an arbitrary admissible evolution. If it held near a putative finite maximal time \(T\) with common \(L>0\), \(0<\beta<1\), and uniformly bounded starting values of the weighted quantity, it would give \(\|\omega(t)\|_\infty\lesssim(T-t)^{-\beta}\), integrable as required by classical Beale–Kato–Majda continuation. The next target is to use the pressure Poisson equation to bound the time-integrated **signed** work \(\langle w,cq-r^2Hq\rangle\) in the weighted-energy identity, retaining cancellations that the pointwise norm hypothesis discards.
