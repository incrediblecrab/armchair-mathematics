REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no error in `integral_cutoff_directional_dissipation`: for smooth \(u\), smooth compactly supported \(\chi\), and any constant direction \(d\), writing \(D_d\) for the directional derivative,
\[
\int_{\mathbb R^3}\!\left(\chi^2\langle u,D_d^2u\rangle+\lvert D_d(\chi u)\rvert^2-\lvert D_d\chi\rvert^2\lvert u\rvert^2\right)\,dx=0.
\]
No decay assumption on \(Du\) is needed. Summing over the coordinate directions shows that the viscous cutoff error is at most \(\|\nabla\chi\|_\infty^2\|u\|_2^2\), so it vanishes for expanding cutoffs with \(\|\nabla\chi\|_\infty\to0\).

The summed bound was **not** Lean-verified: `integral_sub` failed to match `(a i + b i) x` with `a i x + b i x`. The direct repair to try is to give `(ia i).add (ib i)` the explicit type `Integrable (fun x => a i x + b i x)` before rewriting. Independently, line 127 of the prepended library lacks the measurability argument to `eLpNorm_mono_ae`.

The next analytic step is to use the localized dissipation to absorb the kinetic flux and control the remaining pressure flux as the cutoff expands. Even a global energy inequality would not settle `P`: it does not rule out finite-time loss of smoothness, and no admissible data excluding every global witness were found.
