REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no error in `forced_enstrophy_blowup_requires_energy_drop`. The full submission still fails at line 127 of the prepended library, where `eLpNorm_mono_ae` is missing a measurability argument.

The lemma shows that if nonnegative energy \(E\) and enstrophy \(Y\) satisfy the stated differential inequalities and \(Y\) is unbounded on every tail of \([0,T)\), then
\[
cR(t)Z(t)\ge d,\qquad R(t)\ge d\sqrt{2/c}\,\sqrt{T-t},
\]
where \(A(t)=E(t)+a/[2(1+t)^2]+db/[20(1+t)^4]\), \(R(t)=A(t)-\inf_{[0,T)}A\), and \(Z(t)=Y(t)+b/[5(1+t)^5]\).

The square-root bound is sharp for the scalar hypotheses. Take \(T=d=b=1\), \(a=0\), \(c=1/2\), \(E(t)=2\sqrt{1-t}\), and \(Y(t)=1/\sqrt{1-t}\). Then \(E'=-Y\), \(Y'=Y^3/2\), and \(R(t)/\sqrt{1-t}\to2=d\sqrt{2/c}\). This is not a Navier–Stokes counterexample. To exclude finite-time breakdown by this route, one must verify the hypotheses for the maximal smooth branch and use the PDE to force a strictly smaller normalized energy drop along even one sequence approaching the putative endpoint. The scalar estimates alone cannot do that.
