REPORT: Neither `answer_P` nor `answer_notP` was proved. Turn 4 elaborated `curvatureWeightedBudget`: write \(D_i=\mathtt{vcSlope}\), let \(S_i\) be the event that flipping \(i\) changes \(\operatorname{sgn}q(X)\), and take \(r_i>0\). For uniform \(X\),
\[
\sum_i \mathbb E\!\left[\mathbf1_{S_i}\min(1,|D_iq(X)|/r_i)\right]
\le \sqrt{n+K},\qquad
K=\sum_{i,j}\frac{\mathbb E[(D_jD_iq(X))^2]}{r_i^2}.
\]
Thus when \(K\le n\), sensitive edges with \(|D_iq|\ge r_i\) contribute at most \(\sqrt{2n}\). Turn 2 separately compiled `transverseQuadraticPairFlux`, bounding the contribution of a pair of quadratic slopes under its two transverse block hypotheses. Turn 4’s subsequent `curvatureSlabSensitivity` was **not** verified: `norm_num` closed contradictory branches in `dfSideError` before the tactic at the goal ran.

**Remaining gap:** choose scales with \(K=O(d^2n)\) and bound the omitted contribution \(\sum_i\mathbb E[\mathbf1_{S_i}(1-|D_iq|/r_i)_+]\) by \(O(d\sqrt n)\). Dropping the sensitivity condition and counting one-sided slabs instead cannot suffice for every representation. On paper, take the quadratic
\[
q(x)=(1+x_1)\sum_{j=3}^n x_j+x_2/n.
\]
For \(i\ge3\), \(D_1D_iq=1\), so \(K=O(n)\) forces every such \(r_i>1/(2n)\) for sufficiently large \(n\). On \(x_1=-1\), either chosen sign of \(q\) then has cube mass \(1/4\) inside \(|q|<2r_i\), yet **none** of those vertices is sensitive in direction \(i\). The slab sum is therefore linear in \(n\) although its contribution there to the actual deficit is zero. The next target is a bound on the joint event of a small slope **and a sign change**, conditioning on coordinates that switch the slope off rather than charging the whole slab.
