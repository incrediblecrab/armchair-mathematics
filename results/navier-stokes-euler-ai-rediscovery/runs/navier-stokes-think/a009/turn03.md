REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no errors in `cubic_cutoff_pressure_commutator` or its untruncated version. For a finite measure \(\mu\) with \(\mu(B(y,r))\le Mr^3\), a nonnegative cutoff satisfying \(|\phi(x)-\phi(y)|\le L|x-y|\), and a measurable kernel satisfying \(|k(x)|\,|x-y|^3\le\kappa\), the commutator is absolutely integrable without a principal value, with bound
\[
\int |\phi(x)^3-\phi(y)^3|\,|k(x)|\,d\mu(x)
\le 56\kappa M\phi(y)^3+7\kappa L^3\mu(\mathbb R^3).
\]
The full file still fails at line 127 of the prepended library: `eLpNorm_mono_ae hmajor` lacks a measurability argument.

The next pressure-flux step is to take \(d\mu=\mathbf1_{\operatorname{supp}\nabla\phi}|v|\,dx\) for a compactly supported cutoff. Its centered maximal function supplies \(M(y)\); the maximal function’s \(L^2\) bound would then control the first term after integration against \(|v(y)|^2\,dy\). This addresses only the commutator. Even a complete energy estimate would not rule out finite-time loss of smoothness for arbitrary admissible data, and no data excluding every global witness have been found.
