REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `polynomialThreshold_exact_ternary_extraction`: let \(g\) be the ternary sign of \(p\), with \(g=0\) at zeros. There exists \(q\) on the same cube, supported on a subset of the monomials of \(p\), such that
\[
I(\operatorname{sgn}q)\ \ge\
\sum_i \frac{\mathbb E|g(X)-g(X^{\oplus i})|}
{2\Pr[(g(X),g(X^{\oplus i}))\ne(0,0)]},
\qquad 0/0:=0.
\]
Thus extraction preserves multilinearity and does not increase degree. Conversely, a sufficiently small positive constant shift removes all cube zeros without changing the threshold function; for that shifted polynomial the displayed score equals its influence. The remaining gap is exactly whether this score divided by \(d\sqrt n\) is uniformly bounded.

The independent-directions Bessel lemma did not compile. Its two remaining goals are local: apply `Finset.prod_insert` before simplifying the erased set, and reduce the diagonal `if True` with `ite_true`. Even after those repairs, dense quadratics need a different argument. The most direct counterexample search is to evaluate the verified score on families near \(2^d\Pr[p(X)\ne0]=2\), where the earlier near-minimum-support argument loses its gain.
