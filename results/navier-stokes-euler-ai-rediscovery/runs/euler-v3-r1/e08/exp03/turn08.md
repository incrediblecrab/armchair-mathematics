REPORT:

Neither `answer_P` nor `answer_notP` is proved. The localization does give a **signed annular stress bound over a completed stretch doubling**. For an exact affine core it has an explicit endpoint correction. For a smooth flow with an affine first-order jet at the origin, the cutoff stress has a positive small-radius limit on an increasing doubling. Neither result forces a doubling or controls the exterior on successive legs.

**Localization and the affine benchmark.** Write \(r=|x|\), \(n=x/r\), \(m=n_z\), \(Y=3m^2-1\), and \(h=Y/(4\pi r^3)\) away from zero. Let \(\chi=0\) on \(r\le d\), \(\chi=1\) on \(r\ge2d\), and \(A=\{d<r<2d\}\). Since \(\Delta h=0\) and \(\nabla h\) is homogeneous of degree \(-4\),
\[
 \operatorname{curl}(x\times\nabla h)
 =-2\nabla h-(x\cdot\nabla)\nabla h=2\nabla h.
\]
Thus \(\phi=\operatorname{curl}(\chi x\times\nabla h)/2\) equals \(\nabla h\) outside \(2d\), and direct differentiation gives
\[
 q:=\phi-\nabla(\chi h)=\frac{\chi'(r)}{4\pi r^3}(n-3m e_z),
 \qquad B=\int_A v\cdot q .
\]
In particular, \(q\) is supported on the transition annulus. Testing Euler against \(\phi\) gives \(B'=\int(v\otimes v):D\phi\). One can justify this test for a smooth uniformly finite-energy flow by truncating the vector potential at radius \(R\) before taking its curl: the tests converge in \(L^2\), and their derivatives converge uniformly. The gradient \(\nabla(\chi h)\) pairs to zero with the solenoidal velocity by scalar truncation.

There are **two distinct choices of exterior radius**. Put \(H_{>R}=\int_{r>R}(v\otimes v):D^2h\). Then
\[
 \begin{aligned}
 H_{>2d}&=B'-S_{2d},& S_{2d}&=\int_A(v\otimes v):D\phi,\\
 H_{>d}&=B'-S_d,& S_d&=\int_A(v\otimes v):D(\phi-\nabla h).
 \end{aligned}
\]
The subtraction in \(S_d\) matters when the affine core is known only out to \(d\). For either pair \((H_{\rm far},S)\), taking \(w=JJ'\) gives the exact signed identity
\[
 \int_s^t wS=[wB]_s^t-\int_s^t w'B-\int_s^t wH_{\rm far}.
\]
Neither of the first two terms can be discarded. For example, on the affine benchmark \(J=k/\epsilon\), \(\epsilon=1-t\), with the annulus also affine, \(B=-1/\epsilon\). On \(2e\to e\), the endpoint and weight-derivative terms are respectively \(-15/16\) and \(45/64\), in units of \(k^2/e^4\).

For the pressure calculation, write
\[
 Mx=(-ax_1/2-gx_2,\;gx_1-ax_2/2,\;ax_3),\qquad U=Mx.
\]
For the Newtonian pressure reconstructed from the stress, the contribution of the ball on which \(v=U\) is
\[
 H_{\rm ball}=-\frac{61}{70}a^2+\frac25g^2 .
\]
Indeed, with \(T=UU^{\mathsf T}\), the matrix polynomial
\[
 Q=-\frac{r^2T}{14}+\frac{r^4MM^{\mathsf T}}{140}
\]
satisfies \(-\Delta Q=T\). The Newtonian potential of the ball-restricted \(T\) has only spherical degrees zero and two, since the source has only those degrees and the convolution kernel is radial. Its difference from \(Q\) inside the ball is regular harmonic with those same degrees, hence has zero fourth derivatives. Differentiating \(\sum_{ij}\partial_z^2\partial_i\partial_j Q_{ij}\) gives the displayed coefficient. On the benchmark \(a=1/\epsilon,\ g=\gamma/\epsilon\), the axial Euler equation requires \(H=p_{zz}(0,t)=-2/\epsilon^2\). Consequently the required exterior contribution is exactly
\[
 H_{>d}=-\left(\frac{79}{70}+\frac{2\gamma^2}{5}\right)\epsilon^{-2}.
\]
This is a requirement on a finite-energy realization of the core, **not** a pressure reconstruction for the infinite-energy globally affine field.

**What the annulus must supply.** For a persistent affine core, \(a=J'/J\) and \(H=-a'-a^2\). Subtracting the ball contribution yields
\[
 (B+a)'=S_d-\frac9{70}a^2-\frac25g^2 .
\]
In particular, on any completed doubling \(J(t)=2J(s)>0\) with \(J>0\) throughout and \(T_0=t-s>0\),
\[
 \boxed{\quad
 \int_s^t S_d\ \ge\ [B+a]_s^t+
       \frac9{70}\frac{(\log 2)^2}{T_0}+\frac25\int_s^t g^2 .
 \quad}
\]
Here \(\int_s^t a=\log 2\), so the inequality follows from Cauchy–Schwarz. This does not assume \(a=1/\epsilon\) or require monotonicity between the endpoints. The scalar implication, including its endpoint correction, compiled in Lean below. The spatial pressure decomposition is an analytic calculation, not part of that Lean proof.

There is also a local version that does **not** assume an exactly affine ball. For the affine field itself the annular functionals are
\[
 B(U)=-a,\qquad S_d(U)=S_{2d}(U)=\frac9{70}a^2+\frac25g^2 .
\]
For clarity, these are cutoff stresses: the *physical* integral \(\int_A(U\otimes U):D^2h\) is zero. Each component of \(D^2h\) has spherical degree four, whereas \(U_iU_j\) on each sphere has degrees at most two. To compute \(S_{2d}(U)\), integrate by parts on \(A\), using \(\operatorname{div}(U\otimes U)=M^2x\) and \(\phi=q+\nabla(\chi h)\). With \(\langle\cdot\rangle\) the spherical mean, \(P_a=n\cdot Mn=aY/2\) and \(D=n\cdot M^2n=(a^2/4-g^2)(1-m^2)+a^2m^2\), the result is
\[
 \big\langle P_a[-3YP_a+6m(am-mP_a)]\big\rangle
 -\langle YD\rangle-\langle D-3a^2m^2\rangle .
\]
Substitution of \(\langle m^{2j}\rangle=1/(2j+1)\) gives the stated stress. Likewise \(B(U)=\langle P_a-3am^2\rangle=-a\).

Now take any fixed smooth leg with \(v(0,u)=0\) and \(D_xv(0,u)=M(u)\) of the displayed form. Suppose \(\|M\|\le M_0\) and \(|v-Mx|\le Lr^2\) on the ball throughout the leg; such bounds exist on a fixed compact smooth leg. Both cutoff strains are \(O(d^{-5})\), so their stresses differ from the affine values by at most
\[
 C d^{-5}\int_A(2M_0Lr^3+L^2r^4)\,dx
 \le C'(M_0Ld+L^2d^2).
\]
In particular, on an **actual increasing doubling** with this jet, \(w=JJ'\ge0\), either cutoff stress satisfies
\[
 \int_s^t wS\ \ge\
 \frac9{70T_0^2}
 \left[\frac32\big(J(t)^{2/3}-J(s)^{2/3}\big)\right]^3
 +\frac25\int_s^t wg^2
 -C'(M_0Ld+L^2d^2)\int_s^t w .
\]
Indeed \(wa^2=J'^3/J\), and Hölder bounds its integral below by \(T_0^{-2}(\int_s^t J'/J^{1/3})^3\). Thus the signed cutoff work is positive for sufficiently small \(d\) on that fixed leg. The radius is chosen **after** bounding the spatial derivatives on the leg. This is not a uniform-in-scale positivity result for the physical exterior pressure.

**Energy cost checks.** The following additional bounds are analytic, with their coefficients computed symbolically. They quantify why even a positive annular cost does not yet rule out finite-time accumulation.

* For the quintic transition \(c(u)=10u^3-15u^4+6u^5\), \(u=r/d-1\), one has \(|B|\le C_Bd^{-5/2}\|v\|_{2,A}\) and \(|S_d|\le C_Dd^{-5}\|v\|_{2,A}^2\), where
  \[
  C_B^2=\frac{1}{2\pi}\int_0^1\frac{c'(u)^2}{(1+u)^4}\,du
       =\frac{112290-162000\log 2}{\pi},\qquad C_D=\frac{963}{64\pi}.
  \]
  The first formula uses \(\langle|n-3me_z|^2\rangle=2\). For the second, the symmetric strain row-sum bound, after multiplication by \(4\pi d^5\), is \(36+(21/2)\|c'\|_\infty+(3/4)\|c''\|_\infty\), with \(\|c'\|_\infty=15/8,\ \|c''\|_\infty\le6\). On the benchmark doubling set \(y^2=e d^{-5}\int_s^t\|v\|_{2,A}^2\). Testing with \(\eta(u)=u(1-u)\), now in normalized **time** \(u=(t'-s)/e\), kills both endpoints. Since \(\int_0^1\eta/(2-u)^2=3\log2-2\) and \(\int_0^1\eta'^2=1/3\), necessity gives
  \[
   (79/70+2\gamma^2/5)(3\log2-2)
     \le C_B y/\sqrt3+C_Dy^2/4 .
  \]
  The weakest positive-root bound on \(y^2\) is approximately \(0.050639\).

* A stronger comparison subtracts the least-energy solenoidal shell field with the prescribed inner normal velocity. At \(d=1\) and unit strain it is \(V_*=\nabla(F(r)P_2(m))\), \(F=(r^2-32r^{-3})/98\). Indeed \((r^2F')'=6F,\ F'(1)=1,\ F(2)=0\). Integration by parts makes \(V_*\) orthogonal to every solenoidal remainder with zero inner normal trace. Its energy is \(K=-4\pi F(1)/5=62\pi/245\); at radius \(d\) use \(V_{*,d}(x)=dV_*(x/d)\). Direct angular integration gives \(b_*=B(V_*)=-1/49\) and \(s_*=S_d(V_*)=-38391/168070\). For the latter, writing \(P=P_2\), \(L_*=F(1)\), the boundary expression is \(\langle-3P^3+(2L_*+3L_*^2)P|\nabla_SP|^2\rangle\), because \(\operatorname{div}(V_*\otimes V_*)=\nabla(|V_*|^2/2)\). The required mismatch coefficient is \(79/70+2\gamma^2/5+b_*-s_*=22464/16807+2\gamma^2/5\). For \(Y_0^2=e d^{-5}\int\|v-aV_{*,d}\|_{2,A}^2\), the same endpoint-free test bounds this coefficient times \(3\log2-2\) by
  \[
  \left(C_B/\sqrt3+2C_D\sqrt{K\int_0^1\eta^2/(2-u)^2\,du}\right)Y_0
    +C_DY_0^2/4 .
  \]
  These terms come respectively from \(B\) of the remainder, the stress cross term, and its quadratic stress. The resulting excess floor is approximately \(0.00674405\). By orthogonality the total normalized energy is \(K/2+Y_0^2\), hence exceeds \(0.40425\).

* On an arbitrary-time-history doubling of an **exact** affine ball, the same annular test with \(h_4=d^2P_4(m)/(4\pi r^5)\) and curl divisor \(4\) yields an excess floor without the assumption \(a'=a^2\). Write \(B_4,S_4\) for the corresponding inner-radius functionals. Then \(B_4'=S_4\): the inner pressure trace is quadratic and pairs to zero with \(P_4\); the inner advective flux vanishes by \(\langle-5P^2P_4+P\,\nabla_SP\cdot\nabla_SP_4/2\rangle=0\), using \(-\Delta_SP_4=20P_4\). Orthogonality gives \(B_4(V_*)=0\). The same potential-flow boundary calculation gives \(S_4(V_*)=-\sigma\), where \(\sigma=10(L_*-1/2)^2\langle P^2P_4\rangle=6400/16807\). The quintic test constants are \(C_{B4}^2=45(2329-3360\log2)/(224\pi)\), \(C_{D4}=33255/(2048\pi)\). For \(\eta=[4u(1-u)]^{3/4}\), let \(X=\int_0^1\eta(T_0a)^2du\), \(Y_1^2=T_0d^{-5}\int\|v-aV_{*,d}\|_{2,A}^2\), and \(G=\int_0^1\eta'^2=9\pi/4\). The endpoint, cross, and quadratic estimates give
  \[
   \sigma X\le C_{B4}\sqrt G\,Y_1+C_{D4}(2\sqrt{KX}\,Y_1+Y_1^2),
   \qquad X\ge X_0=(\log2)^2\big/\int_0^1\eta^{-1}.
  \]
  Dividing by \(X\) and solving for \(Y_1/\sqrt X\) gives the excess floor
  \(X_0[2\sigma/(\ell+\sqrt{\ell^2+4C_{D4}\sigma})]^2\), where \(\ell=C_{B4}\sqrt{G/X_0}+2C_{D4}\sqrt K\). This is approximately \(0.000284066\) above the kinematic floor \(K(\log2)^2\); the total exceeds \(0.38225\).

For the *physical* dyadic annuli, there is a separate conditional concentration estimate. The eigenvalues of \(4\pi r^5D^2h\) lie in \([-12,24]\), both endpoints sharp. With \(u=m^2\), the meridional block has diagonals \(36u-12,9-21u\) and squared off-diagonal \(576u(1-u)\); its determinants after shifting by \(-12,24\) are \(180u(1-u),180(1-u)(u+3)\). The azimuthal entry is \(3-15u\). If the total negative exterior work \(Q=-\int w H_{>d}\) is positive and \(w\ge0\), let \(p_j\) be the positive part of the negative work on shell \(2^jd<r<2^{j+1}d\), divided by \(Q\). Then \(\sum p_j\ge1\) and
\[
 \sum 32^jp_j\le M=\frac{3\int w\|v\|_{2,r>d}^2}{\pi d^5Q}.
\]
Writing \(C_n=(32^n-1)/(31n)\), if \(C_n\le M\le C_{n+1}\) then
\[
 \sup_j p_j\ \ge\ \frac{32^n-M}{n32^n-(32^n-1)/31}.
\]
Indeed replace all weights with \(j\ge n\) by \(32^n\) and bound each of the first \(n\) deficits by \((32^n-32^j)\sup p_j\). This is sharp for the abstract budget by filling the first \(n\) shells to the displayed fraction and putting the remainder on shell \(n\); no Euler realization of those fractions is asserted.

**What failed.** The signed identity does not prescribe \(B\) at the endpoints. The small-radius estimate controls cutoff stress, not \(H_{>d}\), and loses uniformity with the spatial Taylor remainder. Even the endpoint-free affine-ball energy floors, combined with energy \(E\), only impose a time cost of order \(d^{5/2}/\sqrt E\). Those costs can be summable as the core shrinks. The line gives necessary tests for a proposed evolving exterior, but not a mechanism that forces or prevents a cascade for admissible initial data.

**Compiled Lean text.** These three scalar lemmas compiled without `sorry`; in the last one `H` denotes the total axial pressure Hessian, whereas in the first two it denotes the localized exterior term.

```lean
namespace AxialAnnulus

theorem signed_work_identity {H S B w q : ℝ → ℝ} {a b : ℝ}
    (dB : ∀ t ∈ uIcc a b, HasDerivAt B (H t + S t) t)
    (dw : ∀ t ∈ uIcc a b, HasDerivAt w (q t) t)
    (cH : ContinuousOn H (uIcc a b)) (cS : ContinuousOn S (uIcc a b))
    (cq : ContinuousOn q (uIcc a b)) :
    (∫ t in a..b, w t * S t) =
      w b * B b - w a * B a - (∫ t in a..b, q t * B t) -
        ∫ t in a..b, w t * H t := by
  have cB : ContinuousOn B (uIcc a b) :=
    fun t ht => (dB t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => w s * B s)
        ((q t * B t + w t * H t) + w t * S t) t := by
    convert (dw t ht).mul (dB t ht) using 1 <;> first | rfl | ring
  have i₁ : IntervalIntegrable (fun t => q t * B t) volume a b :=
    (cq.mul cB).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => w t * H t) volume a b :=
    (cw.mul cH).intervalIntegrable
  have i₃ : IntervalIntegrable (fun t => w t * S t) volume a b :=
    (cw.mul cS).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((i₁.add i₂).add i₃)
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃,
      intervalIntegral.integral_add i₁ i₂] at he
  linarith only [he]

theorem signed_work_lower {H S B w q : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (dB : ∀ t ∈ uIcc a b, HasDerivAt B (H t + S t) t)
    (dw : ∀ t ∈ uIcc a b, HasDerivAt w (q t) t)
    (cH : ContinuousOn H (uIcc a b)) (cS : ContinuousOn S (uIcc a b))
    (cq : ContinuousOn q (uIcc a b))
    (hB : ∀ t ∈ Icc a b, L ≤ B t ∧ B t ≤ U) :
    -(∫ t in a..b, w t * H t) + w b * (B b - U) + w a * (U - B a) -
        (U - L) * (∫ t in a..b, max (-(q t)) 0) ≤
      ∫ t in a..b, w t * S t := by
  have db (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => B s - U) (H t + S t) t := (dB t ht).sub_const U
  have cb : ContinuousOn (fun s => B s - U) (uIcc a b) :=
    fun t ht => (db t ht).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun t => max (-(q t)) 0) (uIcc a b) := by
    have e : (fun t => max (-(q t)) 0) = (fun t => (|q t| - q t) * (1 / 2)) := by
      funext t
      rcases le_total (q t) 0 with h | h
      · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
        ring
      · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
        ring
    rw [e]
    exact (cq.abs.sub cq).mul continuousOn_const
  have hi : (∫ t in a..b, q t * (B t - U)) ≤
      ∫ t in a..b, (U - L) * max (-(q t)) 0 := by
    apply intervalIntegral.integral_mono_on hab (cq.mul cb).intervalIntegrable
      (continuousOn_const.mul cm).intervalIntegrable
    intro t ht
    calc
      q t * (B t - U) = (-(q t)) * (U - B t) := by ring
      _ ≤ max (-(q t)) 0 * (U - B t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hB t ht).2)
      _ ≤ max (-(q t)) 0 * (U - L) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hB t ht).1 U) (le_max_right _ _)
      _ = _ := mul_comm _ _
  rw [intervalIntegral.integral_const_mul] at hi
  rw [signed_work_identity db dw cH cS cq]
  linarith only [hi]

theorem affine_doubling_signed_budget {J a g H B S : ℝ → ℝ} {s t : ℝ}
    (hst : s < t) (hJ : ∀ u ∈ uIcc s t, 0 < J u)
    (dJ : ∀ u ∈ uIcc s t, HasDerivAt J (a u * J u) u)
    (da : ∀ u ∈ uIcc s t, HasDerivAt a (-(H u) - a u ^ 2) u)
    (dB : ∀ u ∈ uIcc s t, HasDerivAt B
      (H u - ((-61 / 70 : ℝ) * a u ^ 2 + (2 / 5 : ℝ) * g u ^ 2) + S u) u)
    (cS : ContinuousOn S (uIcc s t)) (cg : ContinuousOn g (uIcc s t))
    (doubling : J t = 2 * J s) :
    (B t + a t) - (B s + a s) +
        (9 / 70 : ℝ) * ((Real.log 2) ^ 2 / (t - s)) +
        (2 / 5 : ℝ) * (∫ u in s..t, g u ^ 2) ≤ ∫ u in s..t, S u := by
  have ca : ContinuousOn a (uIcc s t) :=
    fun u hu => (da u hu).continuousAt.continuousWithinAt
  have dsum (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => B x + a x)
        ((S u - (9 / 70 : ℝ) * a u ^ 2) - (2 / 5 : ℝ) * g u ^ 2) u := by
    convert (dB u hu).add (da u hu) using 1 <;> first | rfl | ring
  have ia : IntervalIntegrable (fun u => (9 / 70 : ℝ) * a u ^ 2) volume s t :=
    (continuousOn_const.mul (ca.pow 2)).intervalIntegrable
  have ig : IntervalIntegrable (fun u => (2 / 5 : ℝ) * g u ^ 2) volume s t :=
    (continuousOn_const.mul (cg.pow 2)).intervalIntegrable
  have iS : IntervalIntegrable S volume s t := cS.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dsum ((iS.sub ia).sub ig)
  rw [intervalIntegral.integral_sub (iS.sub ia) ig,
      intervalIntegral.integral_sub iS ia] at he
  simp only [intervalIntegral.integral_const_mul] at he
  have dlog (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => Real.log (J x)) (a u) u := by
    convert (dJ u hu).log (hJ u hu).ne' using 1 <;> field_simp [(hJ u hu).ne']
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt dlog ca.intervalIntegrable
  change (∫ u in s..t, a u) = Real.log (J t) - Real.log (J s) at hl
  rw [doubling, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hJ s left_mem_uIcc).ne'] at hl
  have hint : (∫ u in s..t, a u) = Real.log 2 := by linarith only [hl]
  have hc := VortexTube.projected_time_action hst ca
  rw [hint] at hc
  have hcs : (Real.log 2) ^ 2 / (t - s) ≤ ∫ u in s..t, a u ^ 2 :=
    (div_le_iff₀ (sub_pos.mpr hst)).mpr (by simpa only [mul_comm] using hc)
  linarith only [he, hcs]

end AxialAnnulus
```
