REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The covering test does give a finite-time result: one explicit Hermite coefficient box around a nonzero Gaussian velocity, including every tail compatible with \(\|A^3u_0\|_2\le1\), has a uniform Sobolev existence interval through \(t=100\). The Fourier and Hermite estimates below are analytic; the rational checks ran exactly, and the scalar comparison lemmas compiled in Lean. No compiled lemma asserts existence of an Euler solution.

**The box and its tail.** Use the unitary Fourier transform and write
\[
 B_k(\xi)=k^2+|\xi|^2,\qquad
 \|f\|_{4,k}=\|B_k^2\widehat f\|_2 .
\]
In Fourier variables \(A=B_1-\Delta_\xi\). Writing \(B=B_1\) and \(f\) for the Fourier-side function, integration by parts gives
\[
 \|Bf\|_2^2\le\|Af\|_2^2+6\|f\|_2^2,\qquad
 \|B^2f\|_2^2\le\|B^2f\|_2\|BAf\|_2+21\|Bf\|_2^2.
\]
For the first inequality expand \(\|Bf-\Delta f\|_2^2\) and use \(\Delta B=6\). For the second, take the real part of \(\langle B^3 f,Af\rangle\); the integration-by-parts correction is bounded by \(\tfrac12\Delta B^3=9B^2+12|\xi|^2B\le21B^2\).

On spectral support \(A\ge D\), put \(s=1+6/D^2\). The first inequality gives \(\|Bf\|_2\le\sqrt{s}\|Af\|_2\), also with \(Af\) in place of \(f\). The second then bounds \(\|B^2f\|_2/\|A^2f\|_2\) by the positive root of \(X^2-\sqrt{s}X-21s/D^2=0\) for \(f\ne0\). Valid upper bounds \((K_D,S_D)\) for that root and \(\sqrt{s}\) are \((21/10,6/5)\) at \(D=4\), and \((4/3,21/20)\) for \(D\ge8\). Expanding \((B+k^2-1)^2\) gives, for \(k\ge1\),
\[
 \|f\|_{4,k}\le G_k(D)\|A^3 f\|_2,\qquad
 G_k(D)=\frac{K_D}{D}+\frac{2(k^2-1)S_D}{D^2}
                   +\frac{(k^2-1)^2}{D^3}.
\]
In particular, for \(N\ge8\), the discarded \(H^4\) norm after truncation at \(A\le N\) and Leray projection is at most \(4\|A^3u_0\|_2/(3N)\): the projection fixes \(u_0\) and contracts the Fourier norm. It need not commute with the truncation.

Take
\[
 \phi(x)=\pi^{-3/4}(-x_2,x_1,0)e^{-|x|^2/2},\qquad U=\phi/216.
\]
Here \(\|\phi\|_2=1\), \(A\phi=6\phi\), and \(\operatorname{div}\phi=0\). Use an orthonormal Hermite eigenbasis of the 12-dimensional vector subspace \(A\le6\) starting with \(\phi\). The box is specified in the coefficients of **\(A^3u_0\)**: the first is in \([1-\delta,1]\), the other eleven are in \([-\delta,\delta]\), and \(\delta=2^{-20}\). The low part of \(A^3(u_0-U)\) has norm at most \(\sqrt{12}\delta\); the entire high part has norm at most \(\sqrt{1-(1-\delta)^2}\), since the first coefficient alone consumes at least \((1-\delta)^2\) of the squared budget. The next eigenvalue is \(8\). Consequently
\[
 \|u_0-U\|_{4,4}
 \le G_4(4)\sqrt{12}\delta+G_4(8)\sqrt{1-(1-\delta)^2}
 <1/640 .
\]

**Certificate through \(t=100\).** Let \(w=u-U\) on the local smooth Sobolev branch, \(e=\|w\|_{4,k}\), and \(R=\mathbb P((U\cdot\nabla)U)\). The comparison field \(U\) is time independent but is **not** an Euler steady solution. Subtracting its projected equation leaves the residual \(R\), the linear terms \(U\cdot\nabla w,w\cdot\nabla U\), and the quadratic term \(w\cdot\nabla w\).

Here are the whole-space constants in the error estimate. Put \(\mu_j=(2\pi)^{-3/2}\int|\zeta|^j|\widehat U(\zeta)|\,d\zeta\). With \(x=|\eta|\) the error frequency, \(s=|\zeta|\) the Gaussian frequency, \(\theta\) their angle, and \(B=k^2+x^2\), the multiplier difference is
\[
 B_k(\eta+\zeta)^2-B^2
 =4Bx s\cos\theta+(2B+4x^2\cos^2\theta)s^2
      +4x\cos\theta\,s^3+s^4.
\]
For \(U\cdot\nabla w\), the undifferenced transport term cancels in the energy pairing. Multiply the absolute difference by \(x|\sin\theta|/B^2\); the sine follows from solenoidality of \(U\). For \(w\cdot\nabla U\), use the full multiplier, multiplied by \(s|\sin\theta|/B^2\), now by solenoidality of \(w\). Young's convolution inequality gives the following two coefficients of \(e\):
\[
\begin{aligned}
 a_1&=2\mu_1+\tfrac{3}{2k}\mu_2+\tfrac{1}{2k^2}\mu_3+\tfrac{1}{3k^3}\mu_4,\\
 a_2&=\mu_1+\tfrac1k\mu_2+\tfrac{12}{5k^2}\mu_3+
                  \tfrac{2}{3k^3}\mu_4+\tfrac1{k^4}\mu_5.
\end{aligned}
\]
Indeed \(|\sin\theta\cos\theta|\le1/2\), \(|\sin\theta\cos^2\theta|\le2/(3\sqrt3)\), \(x/B\le1/(2k)\), \(x/B^2\le1/(3k^3)\), and \(\sup x^3/B^2=3\sqrt3/(16k)\). Gaussian integration gives \(\mu_1=\pi^{1/4}/288\), \(\mu_2=8/(216\,2^{3/2}\pi^{1/4})\), and \((\mu_3,\mu_4,\mu_5)=(5\mu_1,6\mu_2,35\mu_1)\). At \(k=4\) this gives \(a_1+a_2\le26611/1024000\).

For the quadratic self-interaction, the same transport cancellation bounds the four multiplier terms by \(s^j x B^{(4-j)/2}\), \(j=1,\ldots,4\), times coefficients \(2,18/5,2,1\), respectively. At \(j=1\), put the \(s|\widehat w|\) factor in \(L^1\) and \(x B^{3/2}|\widehat w|\) in \(L^2\). At \(j=4\), put \(s^4|\widehat w|\) in \(L^2\) and \(x|\widehat w|\) in \(L^1\). Both endpoints cost at most \(e^2/(8\sqrt\pi\,k^{3/2})\), since Cauchy–Schwarz gives
\[
 (2\pi)^{-3/2}\||\xi|\widehat w\|_1
 \le (2\pi)^{-3/2}
 \left(\int_{\mathbb R^3}\frac{|\xi|^2}{(k^2+|\xi|^2)^4}\,d\xi\right)^{1/2}e
 =\frac{e}{8\sqrt\pi\,k^{3/2}}.
\]
The two intermediate integrands are geometric interpolants of the endpoints; Hölder first in the convolution variable and then in the output variable gives the same bound. Summing the coefficients gives \(b_k=(43/5)/(8\sqrt\pi\,k^{3/2})\).

Finally, before projection the convective residual is \(-\pi^{-3/2}216^{-2}(x_1,x_2,0)e^{-|x|^2}\). In Fourier space the squared length of the projected horizontal frequency vector is \(|\xi|^2\sin^2\theta\cos^2\theta\), now with polar angle from the vertical; its angular factor averages to \(2/15\). Thus
\[
 \|R\|_{4,k}^2=
 \frac{\sum_{j=0}^4 {4\choose j}k^{2(4-j)}(2j+3)!!}
      {30\cdot216^4(2\pi)^{3/2}} .
\]
The numerator at \(k=4\) is \(674523\). With \(\beta=79/1000,\ l=37/1000,\ h=293/1000\), the rational checks give \(b_4<\beta\), \(a_1+a_2<\beta(l+h)\), and \(\|R\|_{4,4}<\beta lh\). Hence the scalar majorant is \(e'\le\beta(e+l)(e+h)\). To avoid differentiating the norm at a zero of \(w\), use \(e_\epsilon=\sqrt{e^2+\epsilon^2}\): the squared-energy inequality gives the same upper differential inequality for \(e_\epsilon\), and the strict initial slack permits \(e_\epsilon(0)\le1/640\).

The compiled comparison bounds \(e_\epsilon(T)\), hence \(e(T)\), by \(315699797/5519000<64\) for \(0\le T\le100\) on the branch. The quantity it controls is \((e_\epsilon+l)/(e_\epsilon+h)\) times \(\exp(-\beta(h-l)t)\); at \(t=100\) the exponential is still at least \(263/2000\), strictly above the initial ratio. By the usual \(H^4\) local existence and continuation theorem, a finite maximal time at or before \(100\) would contradict this uniform bound. This is the analytic step from the scalar lemma to the box lifespan.

**Longer windows and the obstruction.** There is a second family requiring no smallness of the high coefficients beyond the original normalized budget. For \(L\ge16\), use \(U=0,\ k^2=L\). If the low space \(A\le L\) has dimension \(d_L\), take a centered coefficient box of half-width \(16/(L^3\sqrt{d_L})\) in each \(A^3\)-weighted coordinate. Its low norm is at most \(16/L^3\). The graph factors for the low and high parts are at most \(21/40+3L/20+L^2/64\) and \((133/30)/L\), respectively. The compiled arithmetic lemma gives \(e(0)\le5/L\). Since \(b_k\le5/(8L^{3/4})\), setting \(z=L^2 e^2,\ Q=L^{7/4}\) gives
\[
 z(0)\le25,\qquad Qz'\le\tfrac54 z\sqrt z .
\]
The compiled comparison gives \(z(T)\le775\) through \(T=3L^{7/4}/20\). Its proof uses \(10\sqrt z\le z+25\) to show \(Q/(z+25)+t/8\) is nondecreasing. As above, the bound prevents termination of the local branch on this interval.

These windows grow, but **not for a fixed arbitrary datum**. For fixed nonzero \(u_0\), the low norm \(m_L=\|\mathbf1_{A\le L}A^3u_0\|_2\) tends to \(\|A^3u_0\|_2>0\), whereas the permitted low norm tends to zero. Even scaling the datum to \(\alpha u_0\) to fit requires \(\alpha m_L\le16/L^3\). Scaling the certified solution back yields an original-time horizon of only \(\alpha(3L^{7/4}/20)\le 12L^{-5/4}/(5m_L)\), which tends to **zero**. The box method therefore works as a finite-time certificate, but these boxes do not give covers of the normalized class on arbitrarily long horizons. Precompactness supplies finite nets of initial data, not successful evolution certificates at the net points with radii covering their neighbors.

**Compiled Lean text.** These are the scalar results from turns 4 and 5; the oscillator and Euler hypotheses are not proved by this code.

```lean
namespace HermiteCover

theorem riccati_weight {e de : ℝ → ℝ} {T β l h : ℝ}
    (hT : 0 < T) (hlh : l < h)
    (ce : ContinuousOn e (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 < e t + h)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T, de t ≤ β * (e t + l) * (e t + h)) :
    (e T + l) / (e T + h) * Real.exp (-(β * (h - l)) * T) ≤
      (e 0 + l) / (e 0 + h) := by
  let c := β * (h - l)
  let F := fun t => (e t + l) / (e t + h) * Real.exp (-c * t)
  let D := fun t => (de t * (h - l) / (e t + h)^2 - c * ((e t + l) / (e t + h))) *
    Real.exp (-c * t)
  have cf : ContinuousOn F (Icc 0 T) :=
    (((ce.add continuousOn_const).div (ce.add continuousOn_const)
      (fun t ht => (hp t ht).ne'))).mul (by fun_prop)
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (D t) t := by
    have hn := (hp t ⟨ht.1.le, ht.2.le⟩).ne'
    have dq := ((hd t ht).add_const l).div ((hd t ht).add_const h) hn
    have dx : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert dq.mul dx.exp using 1 <;>
      first | rfl | (dsimp [D, F]; field_simp [hn] <;> ring)
  have nd (t : ℝ) (ht : t ∈ Ioo 0 T) : D t ≤ 0 := by
    have hn := hp t ⟨ht.1.le, ht.2.le⟩
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (by positivity : 0 < (e t + h)^2)).2
    calc
      de t * (h - l) ≤ (β * (e t + l) * (e t + h)) * (h - l) :=
        mul_le_mul_of_nonneg_right (hr t ht) (sub_nonneg.mpr hlh.le)
      _ = c * ((e t + l) / (e t + h)) * (e t + h)^2 := by
        dsimp [c]
        field_simp [hn.ne'] <;> ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D hT cf df
  have hn := nd t ht
  rw [he] at hn
  have hs := (div_le_iff₀ (sub_pos.mpr hT)).1 hn
  have hf : F T ≤ F 0 := by linarith only [hs]
  simpa [F, c] using hf

private theorem exp_factor_lower :
    (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * 100) := by
  have h₁ : (46931/50000 : ℝ) ≤ (1 - 79/20000 : ℝ)^16 := by norm_num
  have h₂ : (1 - 79/20000 : ℝ) ≤ Real.exp (-79/20000) := by
    linarith only [Real.add_one_le_exp (-79/20000 : ℝ)]
  calc
    (263/2000 : ℝ) ≤ (46931/50000 : ℝ)^32 := by norm_num
    _ ≤ ((1 - 79/20000 : ℝ)^16)^32 := pow_le_pow_left₀ (by norm_num) h₁ 32
    _ = (1 - 79/20000 : ℝ)^512 := by rw [← pow_mul]
    _ ≤ (Real.exp (-79/20000))^512 := pow_le_pow_left₀ (by norm_num) h₂ 512
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1 <;> norm_num

theorem box_100_bound {e de : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 100)
    (ce : ContinuousOn e (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (hi : e 0 ≤ 1/640)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T,
      de t ≤ 79/1000 * (e t + 37/1000) * (e t + 293/1000)) :
    e T ≤ 315699797/5519000 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    linarith only [hi]
  have pos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < e s + 293/1000 := by
    linarith only [hn s hs]
  have hw := riccati_weight h (by norm_num : (37/1000 : ℝ) < 293/1000) ce pos hd hr
  have hq : (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * T) :=
    exp_factor_lower.trans (Real.exp_le_exp.mpr (by linarith only [hT]))
  have hinit : (e 0 + 37/1000) / (e 0 + 293/1000) ≤
      ((1/640 : ℝ) + 37/1000) / (1/640 + 293/1000) := by
    apply (div_le_iff₀ (pos 0 ⟨le_rfl, h.le⟩)).2
    linarith only [hi]
  have het := hn T ⟨h.le, le_rfl⟩
  have hfrac : 0 ≤ (e T + 37/1000) / (e T + 293/1000) := by positivity
  have hx := (mul_le_mul_of_nonneg_left hq hfrac).trans (hw.trans hinit)
  have hy := (le_div_iff₀ (by norm_num : (0 : ℝ) < 263/2000)).2 hx
  have hz := (div_le_iff₀ (pos T ⟨h.le, le_rfl⟩)).1 hy
  linarith only [hz]

end HermiteCover

namespace HermiteTailCover

theorem full_tail_initial {L low tail e : ℝ} (hL : 16 ≤ L)
    (hl : 0 ≤ low) (hbox : low ≤ 16 / L^3) (htail : tail ≤ 1)
    (herr : e ≤ (21/40 + 3*L/20 + L^2/64) * low + ((133/30)/L) * tail) :
    e ≤ 5/L := by
  have hp : 0 < L := by linarith
  have hc : 21/40 + 3*L/20 + L^2/64 ≤ L^2/32 := by
    nlinarith only [sq_nonneg (L - 16), hL]
  calc
    e ≤ _ := herr
    _ ≤ L^2/32 * (16/L^3) + ((133/30)/L) * 1 :=
      add_le_add (mul_le_mul hc hbox hl (by positivity))
        (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (1/2 + 133/30)/L := by field_simp [hp.ne'] <;> ring
    _ ≤ 5/L := div_le_div_of_nonneg_right (by norm_num) hp.le

theorem full_tail_window {Q T : ℝ} {z dz : ℝ → ℝ} (hQ : 0 < Q)
    (ht : 0 ≤ T) (hT : T ≤ 3*Q/20)
    (cz : ContinuousOn z (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hi : z 0 ≤ 25) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (dz t) t)
    (hr : ∀ t ∈ Ioo 0 T, Q * dz t ≤ 5/4 * z t * Real.sqrt (z t)) :
    z T ≤ 775 := by
  rcases ht.eq_or_lt with he | h
  · rw [← he]
    linarith only [hi]
  let F := fun t => Q / (z t + 25) + (1/8 : ℝ) * t
  let D := fun t => 1/8 - (Q * dz t) / (z t + 25)^2
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < z s + 25 := by
    linarith only [hn s hs]
  have cf : ContinuousOn F (Icc 0 T) :=
    (continuousOn_const.div (cz.add continuousOn_const) (fun s hs => (hp s hs).ne')).add
      (continuousOn_const.mul continuousOn_id)
  have df (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt F (D s) s := by
    have d := ((hasDerivAt_const s Q).div ((hd s hs).add_const 25)
      (hp s ⟨hs.1.le, hs.2.le⟩).ne').add ((hasDerivAt_id s).const_mul (1/8 : ℝ))
    convert d using 1 <;> first | rfl | (dsimp [D, F]; ring)
  have nd (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 ≤ D s := by
    have hz := hn s ⟨hs.1.le, hs.2.le⟩
    have ha : 10 * Real.sqrt (z s) ≤ z s + 25 := by
      nlinarith only [sq_nonneg (Real.sqrt (z s) - 5), Real.sq_sqrt hz]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos (hp s ⟨hs.1.le, hs.2.le⟩))).2
    nlinarith only [mul_le_mul_of_nonneg_left ha hz, hr s hs, hz]
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D h cf df
  have hslope := nd s hs
  rw [he] at hslope
  have hv := (le_div_iff₀ (sub_pos.mpr h)).1 hslope
  have hf : F 0 ≤ F T := by linarith only [hv]
  simp only [F, mul_zero, add_zero] at hf
  have hinit : Q/50 ≤ Q/(z 0 + 25) := by
    apply (le_div_iff₀ (hp 0 ⟨le_rfl, h.le⟩)).2
    nlinarith only [mul_le_mul_of_nonneg_left hi hQ.le]
  have hend : Q/800 ≤ Q/(z T + 25) := by linarith only [hinit, hf, hT]
  have he' := (le_div_iff₀ (hp T ⟨h.le, le_rfl⟩)).1 hend
  by_contra! hbad
  nlinarith only [he', mul_pos hQ (sub_pos.mpr hbad)]

end HermiteTailCover
```
