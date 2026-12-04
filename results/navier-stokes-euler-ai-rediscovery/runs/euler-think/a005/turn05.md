REPORT: Neither `answer_P` nor `answer_notP` was proved. Three lemmas compiled without `sorry`. The strongest, `EulerGlobalSol.inward_pressure_deficit_before_deadline`, concerns a torque-free material trajectory on \([0,T]\) with nonzero axial angular momentum \(g\). Write \(Q=|x_\perp|^2\), \(D=x_\perp\cdot v_\perp\), and \(H=Q\,x_\perp\cdot\nabla_\perp p\). If \(k>0\) and \(Q(0)+2kTD(0)\le0\), then some \(c\in(0,T)\) satisfies
\[
D(t)<0\quad(0\le t\le c),\qquad H(c)<g^2+(2k-1)D(c)^2.
\]
No radial halving or pressure-integrability assumption is needed. For \(0<k<1/2\), the sampled pressure term is strictly below \(g^2\) while the particle is still moving inward.

The other two lemmas quantify this constraint. Set \(A_k=2kQ^{k-2}(g^2+(2k-1)D^2-H)\). `power_radius_pressure_budget` proves, for real \(k\) whenever the integrand is interval-integrable,
\[
Q(T)^k-Q(0)^k-2kTQ(0)^{k-1}D(0)=\int_0^T(T-t)A_k(t)\,dt.
\]
For \(k=1/2\), `radial_pressure_sample_before_deadline` proves that the left side equals \(T^2A_{1/2}(c)/2\) at some interior time, without the integrability hypothesis.

The next step toward `answer_notP` is to exhibit one admissible datum for which every putative global solution has such a trajectory through the deadline and satisfies the **opposite** bound \(H\ge g^2+(2k-1)D^2\) as long as it remains inward. An estimate only at \(t=0\) does not suffice. No such persistence estimate was established, and the lemmas provide no continuation bound for `answer_P`.
