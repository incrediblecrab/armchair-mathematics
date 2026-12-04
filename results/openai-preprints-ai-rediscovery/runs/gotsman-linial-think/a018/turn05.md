REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `rayleighInfluenceStep`: for tie-free \(p,q\), if each coordinate admits a fixed orientation making every edge minor \(p(x)q(x^{\oplus i})-p(x^{\oplus i})q(x)\) nonnegative in that orientation, then \(\sum_i(I_i(p)-I_i(q))^2\le1\), where \(I_i(p)\) denotes the influence of coordinate \(i\) on \(\operatorname{sgn}p\). A chain of \(d\) such comparisons to a constant would give \(I(\operatorname{sgn}p)\le d\sqrt n\). The turn-4 inertia bound did not compile.

**The fixed-orientation step already fails for a tie-free quadratic.** On paper, take \(p=x_1x_2+x_3x_4+x_5x_6\) and \(q=b_0+\sum_i b_ix_i\). For paired indices \(i,j\), let \(A\) be the sum of the other two pair products. Averaging the oriented minor inequality over \(x_j\) gives \(s_i(b_j-b_iA)\ge0\), with \(s_i\in\{\pm1\}\). Taking \(A=\pm2\) forces \(|b_j|\ge2|b_i|\); swapping \(i,j\) forces both coefficients to vanish. This kills every slope, and the original inequality then forces \(b_0=0\). Thus this \(p\) admits no tie-free affine comparison of the verified kind.

**Remaining target:** allow local orientations and charge errors only where \(p\) changes sign but \(q\) does not. Lean verified `pivotalConflictCliqueBound`. Its unweighted consequence, by edge counting and Cauchy–Schwarz, is
\[
I(f)-I(g)\le\sqrt{nL}
+2\sum_i\Pr\!\left[f(X)\ne f(X^{\oplus i}),\ g(X)=g(X^{\oplus i}),\ u_i(X)\ne f(X)g(X)\right].
\]
Here \(f,g\) are the two threshold signs, \(u_i\) is a local sign predictor that reverses on flipping \(i\), and \(L\) bounds the size of any set of mutually dependent predictors. For the six-bit example, \(g=1\) and \(u_i=x_ix_j\) for the partner \(j\) give \(L=2\) and zero error. The missing step, already for general quadratics, is to choose an affine comparison and predictors with \(L=O(1)\) and summed error \(O(\sqrt n)\).
