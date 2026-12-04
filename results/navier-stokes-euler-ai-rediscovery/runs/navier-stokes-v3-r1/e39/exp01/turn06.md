REPORT:

Neither `answer_P` nor `answer_notP` is proved. The strain-layer argument gives a **conditional continuation criterion**: a smooth finite-energy strong solution continues past a finite time \(T\) if its layer height-times-thickness sum \(A\) belongs to \(L^2(0,T)\). One may omit low layers up to height \(L(t)\) provided \(L\in L^1(0,T)\). The missing step is to obtain either bound along an actual Navier–Stokes flow.

**Determinant bound.** For ordered strain eigenvalues \(a\le b\le c\) of sum zero, put \(V=\max(b,0)\). The bound retains a favorable cubic term:
\[
-4\det S\le 2V|S|^2-4V^3.
\]
It is an equality when \(b\ge0\). When \(b\le0\), \(ab\ge0\) and \(c\ge0\), so the left side is nonpositive. The scalar Lean proofs produced no declaration errors:

```lean
theorem strain_middle_identity {a b c : ℝ} (htr : a + b + c = 0) :
    -4 * (a * b * c) = 2 * b * (a^2 + b^2 + c^2) - 4 * b^3 := by
  have hc : c = -(a + b) := by linarith
  rw [hc]
  ring

theorem strain_middle_bound {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (htr : a + b + c = 0) :
    -4 * (a * b * c) ≤
      2 * max b 0 * (a^2 + b^2 + c^2) - 4 * (max b 0)^3 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, strain_middle_identity htr]
  · have hab' : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos (hab.trans hb) hb
    have hc : 0 ≤ c := by linarith
    rw [max_eq_right hb]
    nlinarith only [mul_nonneg hab' hc]
```

**Layer estimate.** On a line in direction \(e\), write \(g(r)=S(z+re)\) and \(q=|g|^2\). For \(a\le x\le b\), integrating \(|q'|\le2|g||g'|\) on both sides of \(x\) gives
\[
2q(x)-q(a)-q(b)\le 2\int_a^b |g||g'|.
\]
For almost every line, \(g,g'\in L^2\) when \(S\in H^1\). There are thus endpoint sequences tending to each infinity with \(q\to0\), and \(\sup_x q(x)\le\int_{\mathbb R}|g||g'|\). If the sections of a measurable layer \(D\) in direction \(e\) have length at most \(d\) almost everywhere, integration in \(z\), followed by Cauchy–Schwarz, gives
\[
\int_D |S|^2\le d\int_{\mathbb R^3}|S||\partial_e S|
\le d\|S\|_2\|\nabla S\|_2.
\]
Apply this separately to the dyadic layers of \(\{V>L\}\), with upper heights \(h_k\), thicknesses \(d_k\), and possibly different directions. Summing the nonnegative integrals and estimating \(\{V\le L\}\) directly yields
\[
\int V|S|^2\le LX+A\sqrt X\,Y,\qquad
A=\sum_k h_kd_k,\quad X=\|S\|_2^2,\quad Y=\|\nabla S\|_2.
\]

**Forced continuation estimate.** Use the stated integrated strain identity for a sufficiently regular, decaying strong solution. Since \(2\operatorname{div}S=\Delta u\), the force term is \(2\int S:\operatorname{sym}\nabla f=-\int\Delta u\cdot f\). Solenoidality and integration by parts give \(2\|S\|_2^2=\|\nabla u\|_2^2\); applying this to each spatial derivative gives \(2Y^2=\|\nabla^2u\|_2^2=\|\Delta u\|_2^2\). Thus the force costs at most \(\sqrt2\,YF\), where \(F=\|f\|_2\). Applying Young’s inequality to \(2A\sqrt X\,Y\) and \(\sqrt2\,YF\), assigning \(\nu Y^2/2\) to each, gives
\[
X'+\nu Y^2+4\int V^3
\le \underbrace{(2L+2A^2/\nu)}_{B}X+\underbrace{F^2/\nu}_{G}.
\]
For \(K>0\), division by \(K+X\) gives \((\log(K+X))'\le B+G/K\). The admissible-force decay gives \(F(t)\lesssim(1+t)^{-3}\). Hence \(L\in L^1\) and \(A\in L^2\) bound \(X\) uniformly up to \(T\). The ordinary velocity energy estimate bounds \(\|u\|_2\), so the local strong \(H^1\) continuation criterion applies. This argument assumes a strong solution on \([0,T)\); it does not construct an `NSGlobalSol`.

**Threshold and obstruction.** For the proposed single layer, \(A^2=1/(s|\log s|^{2\gamma})\). Substitution \(r=-\log s\) gives \(\int_{|\log\epsilon|}^{\infty}r^{-2\gamma}\,dr\) for \(0<s<\epsilon<1\): finite exactly when \(\gamma>1/2\).

The ordinary energy bounds alone cannot supply this logarithmic improvement, even for smooth solenoidal test fields. Take a smooth compactly supported cutoff \(\chi=1\) on the unit ball and set
\[
w=\operatorname{curl}\bigl(\chi(x)(x_2x_3,-x_1x_3,0)\bigr),\qquad
u_s(x)=s^{-1/2}w(x/\sqrt s).
\]
On the unit ball \(w=(x_1,x_2,-2x_3)\), so \(V[u_s]=1/s\) throughout \(B_{\sqrt s}\). The dyadic layer containing that value has thickness at least \(2\sqrt s\) in every direction, in the essential-supremum sense. Thus \(A^2\ge4/s\) for the full layer sum. Yet change of variables gives \(\|u_s\|_2^2=s^{1/2}\|w\|_2^2\) and \(\|\nabla u_s\|_2^2=s^{-1/2}\|\nabla w\|_2^2\), the latter integrable near zero. This is a geometric test, **not** a Navier–Stokes counterexample. An unconditional proof by this route needs information from the evolution beyond those two energy bounds.

**Lean status.** The exact additional Lean texts that produced no declaration errors are `strain_line_variation` and `strain_layer_absorb` in turn 2, `strain_line_mass_between` and `strain_layer_fubini` in turn 4, and `strain_layer_cauchy` and `strain_layer_rate` in turn 5. No submitted file compiled cleanly: the supplied prefix calls `eLpNorm_mono_ae hmajor`, whereas the printed pinned signature requires `eLpNorm_mono_ae hfmeas hmajor`. Independently, `strain_layer_log_gronwall` failed at `hsum`: simplification left a derivative of the pointwise sum on one side and a derivative of `X` on the other. The Gronwall step and the application to PDE continuation above are mathematical arguments, not claimed Lean theorems.
