REPORT: Neither `answer_notP` nor `answer_P` was proved. The strongest verified result is `russell_four_generator_witness`, which compiled without `sorry`. Write \(H=x+x^2y+z^2+w^3\) and \(X=(y,x,z,w,t)\). If four polynomials \(g\) and five recovery polynomials \(p_i\) satisfy
\[
H\mid X_i-p_i(g)\qquad(0\le i<5),
\]
then \(F=p_1-1\) is a counterexample in four variables. Its zero fiber is polynomial because setting \(x=1\) eliminates \(y\). It is not a coordinate because the Russell relation forces \(dF=0\) at \(g(0)\). No inverse identities beyond the five congruences are needed.

The missing step is an explicit tuple satisfying those congruences. The general one-sided critical-point criterion also compiled; the proposed secant obstruction to affine-linear tuples did not. A concrete next step is to filter nonlinear candidates before attempting recovery: differentiating the congruences in \(y,z,w,t\) along \(x=z=w=0\) gives a polynomial left inverse for the corresponding \(4\times4\) Jacobian of \(g\). Its determinant must therefore be a nonzero constant on that plane. This is a necessary test, not a construction.
