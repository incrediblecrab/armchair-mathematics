REPORT:

Neither `answer_P` nor `answer_notP` was proved. The scalar bootstrap works: **a strong solution that reaches a sufficiently late time window cannot subsequently lose regularity through unbounded enstrophy**, assuming the stated PDE estimates and the \(H^1\) continuation criterion. The missing step is proving that the solution reaches that window. A separate Lean-verified scalar example shows that the energy and enstrophy inequalities used here do not imply this step.

**Force and dissipation budgets.** Write \(b(t)^2=\int_{\mathbb R^3}|f(x,t)|^2\,dx\). From `AdmissibleForce`, `admissible_force_budgets` proves that every nonnegative-time slice is square-integrable and that there is \(B\ge0\), depending only on \(f\), such that
\[
\int_0^t b(r)\,dr\le B\quad(t\ge0),\qquad
\int_T^\infty b(r)^2\,dr\le\frac{B^2}{3T^3}\quad(T>0).
\]
Indeed, decay with \(m=0,K=4\) gives
\[
|f(x,t)|^2\le C^2(1+|x|)^{-4}(1+t)^{-4}.
\]
The spatial weight is integrable in dimension three. Taking \(B^2=C^2\int(1+|x|)^{-4}\), integrate \(B(1+t)^{-2}\) for the first bound and \(B^2t^{-4}\) for the second. Reflecting \(t\) to \(|t|\) in the measurability proof avoids assuming anything about \(f\) at negative times.

Let \(A=\|u_0\|_2\), \(a(t)=\|v(t)\|_2\), and \(y(t)=\|\nabla v(t)\|_2^2\). **Assuming** the energy inequality
\[
a(t)^2+2\nu\int_0^t y\le A^2+2\int_0^t ab
\]
on an existing strong-solution interval, with \(a\) continuous and the integrals defined, `scalar_energy_dissipation` gives
\[
a(t)\le A+2B,\qquad
\int_0^t y\le D:=\frac{A^2+2(A+2B)B}{2\nu}.
\]
On each compact time interval, its maximum \(m\) of \(a\) satisfies \(m^2\le A^2+2mB\) by evaluating the inequality at a maximizer. Hence \(m\le B+\sqrt{A^2+B^2}\le A+2B\); substituting this in the work integral gives \(D\).

**Late-time bootstrap.** For smooth compactly supported spatial fields, `convection_compact` proves the Hölder–Sobolev estimate
\[
\|(u\cdot\nabla)u\|_2
\le C\|D^2u\|_2\,\|u\|_2^{1/2}\|Du\|_2^{1/2}.
\]
The factors come from Hölder with exponents \(6,3\), interpolation \(\|u\|_3\le\|u\|_2^{1/2}\|u\|_6^{1/2}\), and the \(2\)-to-\(6\) Sobolev estimate applied to both \(u\) and \(Du\). The Lean result uses Fréchet operator norms. Extending it to the solution slices, controlling the Hessian by the Laplacian in \(L^2\), and justifying the PDE test against \(-\Delta v\) were **not** formalized.

Given the resulting enstrophy inequality, put \(z=\|\Delta v\|_2^2\), choose \(M>0\) with \(a\le M\), and set \(\theta=(\nu/(4C))^4/M^2\) for \(C>0\). When \(y\le\theta\),
\[
\tfrac12y'+\nu z
\le C(M^2y)^{1/4}z+b\sqrt z
\le \tfrac{\nu}{4}z+\tfrac{\nu}{4}z+b^2/\nu.
\]
Thus \(y'\le q:=(2/\nu)b^2\) below the threshold. Choose \(T>0\) so large that \(D/T<\theta/2\) and \(Q:=\int_T^\infty q<\theta/2\). **If \(2T<R\), where \(R\) is the strong lifespan**, then \(\int_T^{2T}y\le D\), so some \(s\in[T,2T]\) has \(y(s)<\theta/2\). At a first crossing \(r\in[s,R)\) of \(\theta\), integration would give \(y(r)\le y(s)+Q<\theta\), a contradiction. In fact \(y(t)\le y(s)+Q\) for every \(s\le t<R\). Together with the bound on \(a\), this supplies the bounded \(H^1\) norm needed by the continuation criterion; that PDE criterion remains an explicit input.

The compiled main lemma is below, with its three helper proofs in turn 10:

```lean
private theorem late_enstrophy_control {y dy q : ℝ → ℝ} {T R D θ : ℝ}
    (hT : 0 < T) (hR : 2 * T < R)
    (hy₀ : ∀ x, 0 ≤ y x) (hyi : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (havg : D / T < θ / 2)
    (hy : ContinuousOn y (Ico T R))
    (hd : ∀ a ∈ Ioo T R, HasDerivAt y (dy a) a)
    (hdi : ∀ s b : ℝ, T ≤ s → s ≤ b → b < R → IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (htail : (∫ x in Ioi T, q x) < θ / 2)
    (hdiff : ∀ a ∈ Ioo T R, y a < θ → dy a ≤ q a) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 ∧
      ∀ t ∈ Ico s R, y t ≤ y s + (∫ x in Ioi T, q x) := by
  obtain ⟨s, hs, hsθ⟩ := small_time_of_dissipation hT hy₀ hyi hD havg
  refine ⟨s, hs, hsθ, ?_⟩
  have inc (b : ℝ) (hsb : s ≤ b) (hb : b < R) (hlo : ∀ a ∈ Ioo s b, y a < θ) :
      y b - y s ≤ ∫ x in Ioi T, q x := by
    have sub (a : ℝ) (ha : a ∈ Ioo s b) : a ∈ Ioo T R :=
      ⟨hs.1.trans_lt ha.1, ha.2.trans hb⟩
    exact enstrophy_increment hs.1 hsb
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt hb⟩)
      (fun a ha => hd a (sub a ha)) (hdi s b hs.1 hsb hb) hq hq₀
      (fun a ha => hdiff a (sub a ha)) hlo
  have no_cross (t : ℝ) (ht : t ∈ Ico s R) : y t < θ :=
    barrier_of_integrated_bound ht.1 hsθ htail
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt ht.2⟩)
      (fun b hb => inc b hb.1 (hb.2.trans_lt ht.2))
  intro t ht
  have h := inc t ht.1 ht.2 (fun a ha => no_cross a ⟨ha.1.le, ha.2.trans ht.2⟩)
  linarith
```

**Why the lifespan gap is substantive.** The verified `scalar_finite_lifespan_profile` takes \(\nu=1\), zero force, and on \(0\le t<1\) sets
\[
e(t)=1+4\sqrt{1-t},\qquad y(t)=(1-t)^{-1/2},\qquad z(t)=y(t)^3 .
\]
Then \(\int_0^t y=2(1-\sqrt{1-t})\), so \(e(t)+2\int_0^t y=5\) exactly. Also \(1\le e\le5\), \(y\ge1\), and \(y^2\le ez\). Since \(y'=z/2\) and \(ey\ge1\), the nonlinear enstrophy inequality holds:
\[
\tfrac12y'+z=\tfrac54z\le 2(ey)^{1/4}z.
\]
Yet for every \(H\ge1\), \(y(1-H^{-2})=H\). Thus even exact energy balance, finite total dissipation, zero force tail, and this enstrophy inequality together permit scalar blow-up before a small-enstrophy time. **These scalars are not a Navier–Stokes counterexample.**

The exact supporting Lean proof texts are in the successful blocks of turns **9** (threshold, absorption, large-window choice), **10** (averaging and bootstrap), **12** (scalar profile), **17** (spatial convection estimate), **18** (force and dissipation budgets), and **19** (lifespan bound). The last block sharpens the diagnosis: if a threshold hit remains ahead of every \(s\in[T,R)\) and the tail is at most \(Q<\theta\), then \(y(s)\ge\theta-Q\) throughout that interval, hence \(R\le T+D/(\theta-Q)\). This is an **upper** bound on when a breakdown could occur, not the **lower** bound on survival that the proposed proof needs. Finding a late small slice of a global weak solution would likewise give only forward control, not smoothness before that slice.
