REPORT:

Every bounded operator \(B\) commuting with the specified ternary shift \(W\) has **essential norm equal to \(\|B\|\)**. In particular, zero is the only compact operator commuting with \(W\). This establishes the proposed obstruction, but proves neither `answer_P` nor `answer_notP`.

**Exact cylinder calculation.** Put \(d=3^m\) and write a starting point as \(h+dt\), with \(0\le h<d\) and \(t\in\mathbb Z_3\). During \(2d\) steps, each head residue other than \(d-1\) contributes its fixed weight twice, giving the factor \(\beta_m^2\). The two visits to \(d-1\) contribute the tail weights \(w_m(t)\) and \(w_m(t+1)\). Thus \(A_m=-3W^{2d}/(\beta_m a_m)^2\) translates by \(2d\) with starting multiplier
\[
F_m(t)=-3w_m(t)w_m(t+1)/a_m^2.
\]
Writing \(t=3u+r\), its three values in order \(r=0,1,2\) are
\[
3,\qquad 3w_{m+1}(u)/a_m,\qquad -3w_{m+1}(u)/a_m.
\]
Their mean is exactly \(1\), and their mean square is \(3+6|w_{m+1}(u)/a_m|^2\). Also \(\|A_m\|=3\): all multipliers have magnitude at most \(3\), with equality on the positive-measure branch \(r=0\).

For cylinders \(x,y\) depending only on the head, translation by \(2d\) preserves their values, and Haar measure makes the head, fresh digit, and remaining tail independent. Consequently
\[
\langle y,A_mx\rangle=\langle y,x\rangle,\qquad
\|A_mx\|^2=C_m\|x\|^2,\qquad
C_m=3+4\sum_{j\ge0}3^{-j}\left(\frac{a_{m+1+j}}{a_m}\right)^2 .
\]
Indeed, the probability of exactly \(j\) trailing twos in \(u\) is \(2/3^{j+1}\), and then \(|w_{m+1}(u)|=a_{m+1+j}\). Hence \(0\le C_m-3\le6(a_{m+1}/a_m)^2=6a_m^4\to0\).

**Passage to the essential norm.** Cylinder density and the uniform bound \(\|A_m\|\le3\) extend the weak return to all \(x,y\). They also extend the norm limit: for any cylinder \(v\),
\[
\limsup_m\big|\|A_mx\|-\sqrt3\|x\|\big|
\le (3+\sqrt3)\|x-v\|.
\]
Thus \(D_m=A_m-I\) satisfies \(D_mx\rightharpoonup0\) and
\[
\|D_mx\|^2=\|A_mx\|^2-2\operatorname{Re}\langle x,A_mx\rangle+\|x\|^2
\longrightarrow 2\|x\|^2.
\]
For compact \(K\), \(\|KD_mx\|\to0\): otherwise a subsequence bounded away from zero would have a norm-convergent subsequence, whose weak limit forces its norm limit to be zero. Since \(BW=WB\) implies \(BD_m=D_mB\),
\[
\|D_mBx\|\le\|B-K\|\,\|D_mx\|+\|KD_mx\|.
\]
Taking limits and cancelling \(\sqrt2\) gives \(\|Bx\|\le\|B-K\|\|x\|\). Taking the operator norm proves the lower bound for every compact \(K\); \(K=0\) attains it.

**Lean status.** The full Lean texts for the abstract implication (`norm_le_compact_perturbation_of_ternary_returns`, turn 3), density extension (turn 4), exact digit moments (turn 7), and essential-norm and compactness conclusion (turn 11) received no errors in those declarations. Every enclosing run nevertheless exited unsuccessfully: the supplied `strip_polynomial_factors` uses induction branch `h` where this Lean version expects `ind`. The concrete Haar realization above is an analytic proof, not an end-to-end Lean theorem about \(W\).

The remaining gap is logical, not a sharper norm estimate. The unilateral shift \(S\) has the same commutant essential-norm property by the same argument with \(D_n=S^n\): its powers are isometries and converge weakly to zero. Yet \(\operatorname{ran}S\) is a nontrivial closed invariant subspace. Thus the obstruction does not establish that every nonzero vector for \(W\) is cyclic.
