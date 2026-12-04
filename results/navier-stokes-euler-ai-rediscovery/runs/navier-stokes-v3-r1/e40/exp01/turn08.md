REPORT:

Neither `Problem.answer_P` nor `Problem.answer_notP` is proved. I obtained a **conditional upper bound on signed error growth** that charges both low–high coupling and the full residual. For a fixed periodic Fourier-polynomial trial, the spectral bound can be made arbitrarily accurate by increasing the cutoff. What remains open is whether, for every admissible datum, trials exist whose residual is small enough relative to that growth bound.

**The quadratic-form certificate.** Write \(\Lambda=(-\Delta)^{1/2}\), \(X=\|\Lambda^{1/2}e\|_2\), \(Y=\|\Lambda^{3/2}e\|_2\), and define the signed linearized form
\[
Q_w(e)=-\langle\Lambda e,(w\cdot\nabla)e+(e\cdot\nabla)w\rangle.
\]
For smooth solenoidal errors on \(\mathbb R^3\), or mean-zero errors on the torus, Hölder and Sobolev give
\[
\|(w\cdot\nabla)e\|_2\le\|w\|_\infty\|\nabla e\|_2,\qquad
\|(e\cdot\nabla)w\|_2\le\|\nabla w\|_3\|e\|_6
 \le C_S\|\nabla w\|_3\|\nabla e\|_2.
\]
By Plancherel, \(\|\nabla e\|_2=\|\Lambda e\|_2\), and Fourier Cauchy–Schwarz gives \(\|\Lambda e\|_2^2\le XY\). Consequently
\[
|Q_w(e)|\le C_wXY,\qquad C_w=\|w\|_\infty+C_S\|\nabla w\|_3.
\]
`galerkin_critical_form` establishes the Hilbert-space combination of these inequalities; it does not formalize the Sobolev or Fourier inputs.

Retain viscosity in the form \(S[e]=Q_w(e)-\nu Y^2/4\). On frequencies above \(N\), \(Y^2\ge N^2X^2\). Completing the square gives \(C_wXY\le 2C_w^2X^2/\nu+\nu Y^2/8\), hence
\[
S[e_{\rm high}]\le dX_{\rm high}^2,\qquad d=2C_w^2/\nu-\nu N^2/8.
\]
If \(w\) is supported at frequencies of radius at most \(K\), each interaction shifts frequency by at most \(K\). Thus the low–high cross term sees only the shell \((N,N+K]\). Let \(a\) bound the low Rayleigh quotient **including viscosity**, and \(b\ge0\) bound the operator norm from that shell into the low block in the \(\dot H^{1/2}\) coordinates. With \(L=X_{\rm low}\) and \(H=X_{\rm high}\),
\[
S[e]\le aL^2+2bLH+dH^2\le \sigma(L^2+H^2),\qquad
\sigma=\frac{a+d+\sqrt{(a-d)^2+4b^2}}2.
\]
For the last inequality, apply Cauchy–Schwarz to \((a-d,2b)\) and \((L^2-H^2,2LH)\); the second vector has norm \(L^2+H^2\). Equivalently, a proposed rate \(D\) passes exactly when \(a\le D,\ d\le D,\ b^2\le(D-a)(D-d)\). In finite real coordinates, nonnegative Gram factorizations of \(aI-M\) and \(b^2I-B^\mathsf{T}B\) certify the required bounds on the low matrix \(M\) and coupling matrix \(B\), respectively. No sign assumption on \(a\) is needed.

The Lean text combining the bounds, using the two scalar lemmas from turn 1, was:
```lean
theorem galerkin_split_bound {ν N C a b L H J Y qL cross qH : ℝ}
    (hν : 0 < ν) (hb : 0 ≤ b) (hL : 0 ≤ L) (hJ : J ≤ H)
    (hlow : qL ≤ a*L^2) (hcouple : cross ≤ b*L*J)
    (hhigh : qH ≤ C*H*Y) (hgap : N^2*H^2 ≤ Y^2) :
    qL + 2*cross + (qH - ν/4*Y^2) ≤
      galerkinBlockRate a b (galerkinTailRate ν N C) * (L^2+H^2) := by
  have ht := galerkin_tail_bound hν hgap hhigh
  have hc := hcouple.trans (mul_le_mul_of_nonneg_left hJ (mul_nonneg hb hL))
  calc
    _ ≤ a*L^2 + 2*b*L*H + galerkinTailRate ν N C * H^2 := by
      nlinarith only [hlow, hc, ht]
    _ ≤ _ := galerkin_two_block _ _ _ _ _
```

**Accuracy for a fixed periodic trial.** There is an additional cancellation in \(b\). For a real solenoidal trial, consider a shift \(m\) joining modes of radii \(r,s\) across the cutoff. Put \(M=|m|\), \(W=|\widehat w(m)|\), and \(\ell=\min(r,s)\). If \(N\ge2K\), then \(|s-r|\le M\le\ell\). Between unit solenoidal polarizations, the transport entry \(T\) has \(|T|\le\ell W\): incompressibility makes the contraction of \(\widehat w(m)\) with either frequency the same. Reverse transport contributes the negative adjoint. The forward and reverse stretching entries \(F,B\) each have magnitude at most \(MW\), since their derivative falls on \(w\). After symmetrizing in the weighted coordinates the entry is bounded by
\[
\frac{|(s-r)T+sF+rB|}{2\sqrt{rs}}
\le\frac{MW(\ell+s+r)}{2\sqrt{rs}}\le 2MW,
\]
because \(s+r\le3\ell\) and \(\ell\le\sqrt{rs}\). Each frequency shift is an \(\ell^2\) isometry before projection, so \(b\le2\sum_m |m|\,|\widehat w(m)|\), independently of \(N\).

In particular, if \(a_N\) is the *actual* low-block maximum, then for \(d<a_N\), rationalizing the square root gives
\[
0\le \sup_{X=1}S[e]-a_N\le \sigma-a_N\le\frac{b^2}{a_N-d}.
\]
The low spaces are nested, so \(a_N\) is bounded below by the quotient of any one fixed included mode. Since \(d\to-\infty\) quadratically, the enclosure gap is \(O_w(N^{-2})\) at fixed viscosity. This is a fixed-*trial* result, not uniform control along a sequence of evolving trials. The signed-pair argument here is mathematical, not Lean-verified.

**Full residual and first exit.** Let \(R\) be the \(\dot H^{-1/2}\) norm of the full solenoidal equation residual of \(w\), not just its Galerkin projection. Pairing with \(\Lambda e\) costs at most \(RY\) by Fourier duality. The error self-interaction costs at most \(cXY^2\), by Hölder with three \(L^3\) factors \(e,\nabla e,\Lambda e\) and \(\dot H^{1/2}\hookrightarrow L^3\). Thus, for \(E=X^2\), while \(cX\le\nu/4\),
\[
\frac{E'}2\le Q_w(e)-\nu Y^2+cXY^2+RY
\quad\Longrightarrow\quad
\frac{E'}2+\frac{\nu}{4}Y^2\le \sigma E+\frac{R^2}{\nu}.
\]
This uses \(RY\le\nu Y^2/4+R^2/\nu\); it does not discard residual modes above the cutoff. Put \(m(t)=\exp(-2\int_0^t\sigma)\) and \(G(t)=(2/\nu)\int_0^t mR^2\). For \(c>0\) take \(\theta=(\nu/(4c))^2\). If \(E(0)+G(t)<m(t)\theta\) throughout the interval, then \(m(t)E(t)\le E(0)+G(t)\) throughout: up to a first hit of \(\theta\), \((mE-G)'\le0\), and at the hit the strict margin gives a contradiction. This preserves the benefit of negative signed growth rates.

**Verification and remaining gap.** The tail, two-block, residual, finite Gram, finite-shift, and final weighted first-exit declarations received no declaration errors. Every complete replay nevertheless exited with an error in the supplied prefix: its `eLpNorm_mono_ae hmajor` call requires the measurability argument before `hmajor` on this pin. The separate `galerkin_signed_pair` attempt also reported ambiguous `abs` and a heartbeat timeout. There was no clean file or axiom audit.

On \(\mathbb R^3\) the low-frequency ball is still infinite-dimensional. The operator-discrepancy lemmas allow a certified finite-rank approximation error to be charged, but no such approximation was instantiated for the stated problem. More fundamentally, increasing \(N\) sharpens the rate for a *given* trial; it does not reduce that trial’s full residual. I have no construction meeting the strict residual margin on every required interval for arbitrary admissible data. The certificate is therefore useful for testing individual trials, but a failed test is not a counterexample and a successful individual test does not prove `P`.
