REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `ParitySlice.parity_slice_best` without `sorry`. For a Boolean \(f\) of degree \(d\), replace input \(z\) by \(\varepsilon\prod_{j\in T}x_j\). Write \(a_i=\widehat f(\{i\})\) and \(b_i=\widehat f(\{z\}\cup(\{i\}\triangle T))\) for \(i\ne z\). Choosing the better sign \(\varepsilon\) and then reflecting the remaining inputs gives a Boolean function on one fewer input with singleton sum exactly
\[
\max_{\varepsilon=\pm1}\sum_{i\ne z}|a_i+\varepsilon b_i|.
\]

Lean also verified when this substitution preserves the degree cap: every supported mask \(\{z\}\cup U\) must satisfy \(|U\triangle T|\le d\). This is automatic for singleton \(T\). For a triple \(T\), it is equivalent to \(T\) meeting every supported mask through \(z\) of size \(d-1\) or \(d\).

The remaining gap is to rule out a minimum-arity violation of the sharp bound. In such a violation, the displayed maximum must be at most \(\sqrt d\) for **every** degree-preserving substitution; otherwise the smaller function still violates the bound. A concrete next step is to impose these inequalities on the candidate odd quintic spectra: every triple meeting all supported degree-five masks through \(z\) gives a constraint coupling individual cubic and quintic coefficients, not just their level sums.
