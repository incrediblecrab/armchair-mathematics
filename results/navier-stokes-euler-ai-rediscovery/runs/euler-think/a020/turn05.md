REPORT: Neither `answer_P` nor `answer_notP` was proved. `EulerGlobalSol.material_velocity_gradient` compiled without `sorry`. Along a material path \(x\), write \(G(t)=D_xv(x(t),t)\) and \(H(t)=D_x\nabla p(x(t),t)\). The lemma proves that for every fixed vector \(w\) and every \(t>0\) with \(x'(t)=v(x(t),t)\),
\[
\frac{d}{dt}\bigl(G(t)w\bigr)=-H(t)w-G(t)^2w.
\]

The open-interval lemma `material_pressure_primitive_on`, intended to prove \(\int_a^b H(s)w\,ds=G(a)w-G(b)w-\int_a^b G(s)^2w\,ds\) **without assuming a global solution**, did not compile. Two errors remain: Lean inferred the wrong path in a continuity composition, and the local evaluation helper `ev` had incompatible universes. The proposed repairs are to type the outer continuity proof explicitly as `ContinuousAt V (k s)` before composing, and to specialize `ev` to spaces in `Type`.

**Remaining analytic gap:** The identity does not bound the pressure primitive \(A(s)=\int_a^s H(u)\,du\). A sufficient next target on a smooth branch approaching a finite time \(T\) is
\[
\int_a^b (T-s)\|A(s)\|^2\,ds
\le C+\theta\log\frac{T-a}{T-b},\qquad 0\le\theta<1,
\]
uniformly over material paths and \(a<b<T\) for fixed \(a\). The earlier Jacobi estimate would then give time-integrable vorticity growth for classical continuation. The next step is to estimate the signed combination \(G(a)-G(s)-\int_a^s G(u)^2\,du\), retaining cancellation rather than bounding its terms separately. No such estimate was obtained for arbitrary admissible data.
