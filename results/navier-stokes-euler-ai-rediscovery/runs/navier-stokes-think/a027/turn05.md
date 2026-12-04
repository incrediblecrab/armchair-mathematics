REPORT: Neither `answer_notP` nor `answer_P` was proved. No explicit admissible datum and force were found for which every `NSGlobalSol` is excluded.

Lean reported no declaration errors for two partial results. `NSGlobalSol.skew_acceleration_transport` cancels the pressure at every \(t\ge0\), including \(t=0\): writing \(U=v(\cdot,t)\), \(L=DU(x)\), \(A=\partial_t v-\nu\Delta U-f\), and \(W=\langle b,\partial_a U\rangle-\langle a,\partial_b U\rangle\), it gives
\[
\partial_a\langle b,A\rangle-\partial_b\langle a,A\rangle+\partial_U W
=\langle a,L^2b\rangle-\langle b,L^2a\rangle.
\]
Separately, `subriccati_time` shows that if \(w\) is differentiable for all positive times and \(s,c,w(s)>0\), then \(w'(t)<c\,w(t)^2\) for some \(s<t<s+1/(c\,w(s))\).

The Lean proof connecting these results failed in `interior_skew_deriv` at the space-time slice derivatives. The constant-map arguments were reversed, and the spatial chain rule needs the composition with \(F(y,t)=v(y,t)\) made explicit. The supplied library also failed independently at line 127: `eLpNorm_mono_ae hmajor` lacks a measurability argument. No clean build or axiom audit was obtained.

The missing estimate for this route is **persistence of stretching**: for one explicit admissible choice of data, prove that every putative global solution has a vorticity component \(W(s)>0\) whose net production, including viscosity, transport, and forcing, stays at least \(cW(t)^2\) throughout that interval. The scalar lemma would then give a contradiction. Positive stretching at the initial time does not give that interval estimate.
