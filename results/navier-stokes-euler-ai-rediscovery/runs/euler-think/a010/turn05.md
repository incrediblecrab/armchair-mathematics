REPORT: Neither `answer_P` nor `answer_notP` was proved. `projected_acceleration_power_envelope` compiled without `sorry`. For \(q'=u,\ u'=a\) and \(\beta>0\), it suffices to check the acceleration bound at times \(c\) when \((T-c)^\beta\|q(c)\|\) is a running maximum. If at each such \(c\) and every \(0<s<c\),
\[
\langle q(c),a(s)\rangle\le
\frac{\beta(\beta+1)}{(T-s)^2}\|q(c)\|\,\|q(s)\|,
\]
then
\[
\|q(t)\|\le
\max\!\left\{T^\beta\|q(0)\|,\frac{T^{\beta+1}}{\beta}\|u(0)\|\right\}(T-t)^{-\beta}.
\]
For \(0<\beta<1\), this envelope is integrable up to \(T\).

The next formal step is to finish `material_line_pressure_jacobi` and apply it to a material line initially tangent to vorticity. Its proof did not compile: two errors remain, one at the `1 ≠ 0` differentiability side condition and one in the chain rule for `gradient p`.

The **analytic gap** is to prove the displayed projection bound for transported vorticity \(q\), with \(a(s)=-\nabla^2p(X(s),s)q(s)\), uniformly over particle paths for some \(\beta<1\) near any putative finite maximal time \(T\). Admissibility bounds the initial prefactor, not this later pressure term. Such an estimate would give the time-integrated vorticity bound required for smooth continuation.
