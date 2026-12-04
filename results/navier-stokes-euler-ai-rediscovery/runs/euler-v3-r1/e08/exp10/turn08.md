REPORT:

Neither `answer_P` nor `answer_notP` is proved. The two-snapshot test gives a **positive global discrepancy on a fixed classical evolution**. It also gives a local discrepancy, but only after subtracting the initial vorticity mass of labels that escape. Neither estimate forces a shrinking recurrence to occur.

**Global discrepancy.** Let \(\Phi_t\) be the volume-preserving classical flow starting at time \(a\), let \(M_q(A)=\int_A|\omega(a,x)|^q\,dx\), and write \(M_q=M_q(\mathbb R^3)\). Suppose \(0<M_q<\infty\), \(0<q\le1\), and \(L=\int_a^b\|Dv(t)\|_\infty\,dt<\infty\). For \(0<\lambda<1\), \(\kappa>0\), and any center \(c\), set \(W(x)=\kappa\omega(a,(x-c)/\lambda)\). Then
\[
\int_{\mathbb R^3}|\omega(b,x)-W(x)|^q\,dx
\;\ge\; \bigl(e^{-qL}-\lambda^3\kappa^q\bigr)M_q.
\]
Indeed, \(z(t)=\omega(t,\Phi_t(x))\) satisfies \(z'=Dv(t,\Phi_t(x))z\). The derivative of \(|z|^2\) lies between \(-2\|Dv(t)\|_\infty|z|^2\) and \(2\|Dv(t)\|_\infty|z|^2\). Integrating gives \(e^{-L}|z(a)|\le |z(b)|\le e^L|z(a)|\), including at zero vorticity. Volume preservation thus gives \(\int|\omega(b)|^q\ge e^{-qL}M_q\), with finiteness from the upper bound. Changing variables gives \(\int|W|^q=\lambda^3\kappa^qM_q\). Finally, \(|\omega(b)|^q\le|\omega(b)-W|^q+|W|^q\).

The coefficient is positive **exactly when** \(q(L+\log\kappa)<3\log(1/\lambda)\). If the moments exist for all small positive \(q\), the lower bound *relative to \(M_q\)* tends to \(1-\lambda^3\). Finiteness at just one exponent would not justify taking this limit. For admissible initial velocity, rapid decay with \(K=4/q\) bounds \(\|D^m u_0(x)\|^q\) by \(C^q(1+|x|)^{-4}\), which is integrable. This covers initial vorticity since each curl component is a difference of two first derivatives.

**What survives in a ball.** Let \(H\subset A\) be the escaped labels, with \(\Phi_b(A\setminus H)\subset B\). Integrating the transport lower bound only on \(A\setminus H\), then using subadditivity on \(B\), gives
\[
\int_B|\omega(b)-W|^q
\;\ge\; e^{-qL}\bigl(M_q(A)-M_q(H)\bigr)-\int_B|W|^q.
\]
Only the retained labels need the distortion lower bound. If \(|\omega(a)|^q\le M\) on \(H\), one may replace \(M_q(H)\) by the upper bound \(M|H|\). **Exit volume alone is not lost vorticity mass.**

In normalized time \(t=1-e^{-s}\), the physical positions \(Z=e^{-2s/5}Y\) have speed \(\dot Z=e^{-s}v(t,Z)\). For labels exiting \(B_R\) from \(B_r\) by log-time \(S>0\), let \(\tau\) be their first exit time. Each travels at least \(R-r\) by \(\tau\). Cauchy–Schwarz gives
\[
(R-r)^2\le S\int_0^S|\dot Z|^2\,ds .
\]
Integrating over exiting labels and using the **original**, not stopped, volume-preserving flow gives \(\int_H|\dot Z(s)|^2\le Ee^{-2s}\). Consequently
\[
|H|\le \frac{ES(1-e^{-2S})}{2(R-r)^2}.
\]
There is also a sharper analytic bound: weighted Cauchy–Schwarz gives \((R-r)^2\le(1-e^{-S})\int_0^S e^s|\dot Z|^2ds\) on each exiting label, hence \(|H|\le E(1-e^{-S})^2/(R-r)^2\). These are exits from a fixed ball in **\(Z\)**, not from a fixed ball in similarity coordinates \(Y\).

**Spatial \(L^2\) strain alternative.** On an initial label set \(A\) of volume \(m>0\) with \(|\omega(a)|\ge\delta>0\), put \(D(x)=\int_a^b\|Dv(t,\Phi_t(x))\|\,dt\) and \(J=\int_a^b\|Dv(t)\|_2\,dt\). Volume preservation and spatial Cauchy–Schwarz give \(\int_A D\le\sqrt m\,J\). The trajectory estimate gives \(|z(b)|\ge\delta e^{-D}\); Jensen on \(dx/m\) over \(A\) therefore gives
\[
\|\omega(b)\|_1\ge m\delta\,e^{-J/\sqrt m}.
\]
The same argument gives a global \(q\)-discrepancy test without \(L^\infty\) strain. If \(f=|\omega(a)|^q\in L^1\cap L^2\), use the probability measure \(f\,dx/M_q\). Its mean cost is at most \(J\|f\|_2/M_q\), by Fubini and Cauchy–Schwarz. Thus the global discrepancy bound holds with \(e^{-qL}\) replaced by \(\exp(-qJ\sqrt{M_{2q}}/M_q)\), using extended nonnegative integrals if needed. For bounded nonzero initial vorticity with all small moments finite, this factor tends to one: \(M_{2q}\le\|\omega(a)\|_\infty^qM_q\) and \(M_q\ge m\delta^q\) on any such seed set. This weighted extension and the sharper exit bound are analytic deductions, not Lean-checked declarations.

**Lean proof record.** The exact proof texts are the following verbatim ranges of the submitted Lean blocks, all in `Problem.TwoSnapshot`:

| Source | Proof text | Compiler status |
|---|---|---|
| Turn 5 | `exit_action` through `exit_volume` | Full block exited 0 |
| Turn 6 | `stretching_lower` through `material_L2_floor`, including `mass_from_mean_cost` and `strain_average` | Full block exited 0 |
| Turn 7 | `mismatch` through `retained_mass`, including `snapshot_mass`, `positive_gap_near_zero`, and `global_floor`; separately, `logtime_kinetic` through `initial_derivative_qmoment` | No errors reported in these declarations; full block exited 1 |

The turn-7 failure was in `local_floor_with_escape`: `simpa using size` did not match `volume.real H` with `(volume H).toReal`. I do not count that packaged lemma as compiled. The exact lost-mass inequality precedes that conversion: it follows by subtracting \(\int_B|W|^q\) from `retained_mass` and applying `mismatch` for `volume.restrict B`.

The line is useful for **excluding a specified recurrence**, not for deciding global regularity. The Lean results take flow transport, distortion or strain, and the relevant integrability as hypotheses; they do not derive them for an arbitrary `EulerGlobalSol`. More fundamentally, a singular evolution need not approximate a shrinking copy of an earlier snapshot, and a global discrepancy need not lie in the proposed singular core.
