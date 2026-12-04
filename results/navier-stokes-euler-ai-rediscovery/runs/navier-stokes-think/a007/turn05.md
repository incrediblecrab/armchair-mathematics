REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no errors in `NSGlobalSol.hasDerivWithinAt_cutoff_energy` or `NSGlobalSol.integral_cutoff_energy_balance`. For any existing witness, writing \(e=|v|^2/2\), the first gives the pointwise identity
\[
\partial_t(\phi e)
=\phi(\nu\,v\cdot\Delta v+v\cdot f)
 +(e+p)v\cdot\nabla\phi-\operatorname{div}\!\bigl(\phi(e+p)v\bigr),
\]
including the right derivative at \(t=0\). The second identifies the integral of the right-hand side over \(K\times[0,T]\) with \(\int_K\phi(e(T)-e(0))\) for every compact \(K\), smooth \(\phi\), and \(T\ge0\). The full file still fails at line 127 of the prepended library: `eLpNorm_mono_ae` requires a measurability argument before `hmajor`.

The next step is to take \(\phi\) supported inside \(K\), integrate the viscous term by parts to expose dissipation, and control the pressure and kinetic fluxes as the cutoff expands. Even a global energy inequality would not close the main gap: it would neither preclude finite-time loss of smoothness for arbitrary admissible data nor exhibit data for which every global witness is impossible.
