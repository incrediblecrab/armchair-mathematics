REPORT: Neither `answer_notP` nor `answer_P` was proved. `compact_affine_launch` and `compact_spinning_strain_launch` compiled without `sorry`. They construct an admissible velocity that vanishes outside radius \(2\) and equals \((-x_1/2-x_2,\ x_1-x_2/2,\ x_3)\) on the open unit ball. Its initial axial angular momentum there is \(x_1^2+x_2^2\), strictly positive off the axis.

`spinning_strain_material_work` also compiled without `sorry`. Along a material path from the core on \([0,1]\), let \(y,w,a\) be the horizontal position, velocity and negative pressure gradient. Set \(J(w_1,w_2)=(-w_2,w_1)\). For every real \(k\) for which the displayed integrand is integrable, the lemma gives
\[
\int_0^1\!\left[2(1-t)(|w|^2+y\cdot a)-2k(y_1a_2-y_2a_1)\right]dt
+k^2|w(1)|^2
=2k|y(0)|^2+|y(1)+kJw(1)|^2.
\]

**Remaining gap:** To exclude every global solution by this identity, it would suffice to bound the left side strictly below \(2k|y(0)|^2\) on some path for some \(k>0\) in each putative solution. The construction fixes the initial velocity but gives no positive-time bound on the pressure work or torque. The next step is to estimate their signed integrals over a transported packet of core particles: if transport preserves volume there, the energy ceiling controls the packet’s integrated endpoint kinetic term, whereas it does not bound the speed of an individual particle.
