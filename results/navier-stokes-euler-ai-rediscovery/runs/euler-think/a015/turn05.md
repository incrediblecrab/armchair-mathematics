REPORT: Neither `answer_notP` nor `answer_P` was proved. `EulerGlobalSol.ballistic_error_deriv` and `EulerGlobalSol.crossing_rays_pressure_impulse` compiled without `sorry`.

For a prescribed ray \(r_y(t)=y+t u_0(y)\), write \(e_y=u_0(y)-v(r_y(t),t)\), \(A_y=D_xv(r_y(t),t)\), and \(G_y=\nabla p(r_y(t),t)\). The first lemma gives \(e_y'=G_y-A_y e_y\). If two rays meet at \(T>0\), set \(d=u_0(a)-u_0(b)\). The second lemma proves that continuous tests satisfying \(q_y'=A_y^\top q_y\) on \((0,T)\) and \(q_a(T)=q_b(T)=d\) obey, assuming integrability,
\[
\int_0^T \bigl(\langle q_a,G_a\rangle-\langle q_b,G_b\rangle\bigr)\,dt=\|d\|^2.
\]
These are prescribed straight rays, not material trajectories. Their crossing forces a pressure impulse, not a singularity.

For the translating-core datum, every \(a\in B_{1/4}(0)\) has \(u_0(a)=e_1\) and \(u_0(a+e_1)=0\), so the paired rays meet at \(T=1\) and the required impulse is exactly \(1\). The next step is to construct the adjoint tests for this family and average the identity against a smooth nonnegative weight of mass one. An independent upper bound **strictly below \(1\)** for that signed average in every putative global solution would refute `P`. No such bound was established.
