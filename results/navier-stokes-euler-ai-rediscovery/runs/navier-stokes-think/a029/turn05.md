REPORT: Neither `answer_notP` nor `answer_P` was proved. No explicit admissible initial velocity and force were shown to exclude every global smooth solution.

Lean reported no declaration errors for `NSGlobalSol.material_vorticity_pair` and `NSGlobalSol.material_deficit_budget`. The first identifies the derivative \(R=W'\) of an oriented vorticity component along a material trajectory at positive times; pressure cancels. The second proves that for \(0<s<T\), \(c>0\), and any continuous \(B\) satisfying \(B(t)\ge (T-t)^2(cW(t)^2-R(t))\) on \([s,T]\),
\[
\int_s^T B(t)\,dt\ \ge\ (T-s)^2W(s)-(T-s)/c.
\]
The proposed strict refinement did not compile. The supplied library also failed independently at line 127 on a missing measurability argument to `eLpNorm_mono_ae`. No clean build or axiom audit was obtained.

The missing step is an **upper bound** contradicting this lower bound for one explicit choice of data. For example, if \(W(s)>0\), taking \(T=s+2/(cW(s))\) makes the lower bound \(2/(c^2W(s))\). It would suffice to find, in every putative solution for those data, a trajectory and a majorant \(B\) with integral strictly below that threshold. Positive initial stretching alone gives no such interval estimate.
