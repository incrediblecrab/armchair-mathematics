REPORT: Neither `answer_notP` nor `answer_P` was proved. Lean accepted `exchange_square_shift_counterexample`: if an automorphism sends \(T\) to \(T-p(T^2,x)\), and a point \(z\) satisfies \(\nabla_xp(z)=0\) and \(d=\partial_Tp(z)\ne0\), then
\[
F=T-\bigl(p+(2d)^{-1}-p(z)\bigr)^2
\]
has polynomial quotient but is not a coordinate. Lean also accepted `exchange_square_critical_ideal`: the automorphism hypothesis forces \(1-4T(\partial_Tp)^2\) to be a unit modulo \((\nabla_xp)\). Thus the critical point of \(F\) would lie on a **nonzero** fiber. The separate square-remainder lemma did not compile.

The missing witness is an explicit automorphism and point satisfying those hypotheses. The next search can exclude any family for which \(T-p(T^2+c,x)\) is smooth as a polynomial map for every \(c\ne0\): a witness would make this map critical at \(((2d)^{-1},z_x)\) for \(c=z_T-(2d)^{-2}\ne0\). For each remaining certified automorphism, a proper ideal \((\nabla_xp,\ s\partial_Tp-1)\) would certify existence of the required point.
