REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `quadratic_replica_window`: if \(q\) is any centered, variance-one quadratic on the cube and \(S_m\) is the sum of \(m\) independent copies, then every half-open interval \(J=[u,u+1/64)\) satisfies
\[
\Pr[S_m\in J]\le \sqrt{\frac{32768}{m+1}}.
\]
No restriction on the largest coefficient is needed. This controls threshold windows, not the sum of crossing probabilities over cube edges.

The next target is repeated weighted squares. `folded_square_flux_from_window` did **not** compile: `foldLift_increment` has two unresolved absolute-value rewrites, for \(|r^2|\) and \(|F(s^2)-F(0)|\). After repairing those with explicitly typed equalities, condition on the bit with largest coefficient and write \(L=A\varepsilon+R\). The useful moment identity, not yet formalized, is
\[
\mathbb E[(2AR)^2+R^4]
=\operatorname{Var}(L^2)+(\mathbb E R^2)^2
\le \tfrac32\operatorname{Var}(L^2),
\]
where the inequality uses that \(|A|\) is the largest coefficient. This puts the remaining coordinates at the scale of the verified window bound. The conditioned bit’s edge and the conversion to `averageSensitivity` still need proofs; even success there would not cover general overlapping quadratics or higher degrees.
