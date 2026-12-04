REPORT:

Neither `answer_P` nor `answer_notP` is proved. The shrinking-circle test gives a **Lean-verified necessary pressure budget** for an inward cascade. The pressure calculation also identifies a limitation: even fixing the initial energy and the velocity in a neighborhood of the circle does not fix the sign of \(H-g^2\), or bound its magnitude. These are instantaneous examples, not successive stages of one solution.

**The radial test.** On a classical axisymmetric material circle of radius \(r>0\), write \(v=\dot r\), \(g=rU_\theta\), and \(H=r^3\partial_r p\), evaluated on the circle. Angular momentum conservation makes \(g\) constant, and radial momentum gives \(\dot v=(g^2-H)/r^3\). Consequently, for any constant \(k\),
\[
\frac{d}{dt}\left(v^2-\frac{k}{r^2}\right)
=\frac{2v}{r^3}(g^2+k-H).
\]
There are three consequences.

1. If \(v<0\) and \(H\le g^2-\varepsilon\) throughout a leg starting at \(a\), take \(k=-\varepsilon\). Then \(v^2+\varepsilon/r^2\) is nonincreasing. For \(\varepsilon>0\) this gives the explicit barrier \(r(t)^2\ge\varepsilon/(v(a)^2+\varepsilon/r(a)^2)>0\).
2. On a strictly inward crossing from \(r(a)\) to \(r(b)=r(a)/2\), choose \(k=[4(r(b)v(b))^2-(r(a)v(a))^2]/3\). The work quantity has equal endpoint values, so Rolle's theorem gives an interior point \(c\) with \(H(c)-g^2=k\). Thus if \(H\le g^2-\delta_j\) on dyadic leg \(j\), writing \(y_j=-r(\tau_j)v(\tau_j)\) gives \(3\delta_j+4y_{j+1}^2\le y_j^2\). Multiplying by \(4^j\) and summing yields the verified budget
   \[
   3\sum_{j<N}4^j\delta_j+4^Ny_N^2\le y_0^2.
   \]
   Even deficits tending to zero can rule out an infinite inward cascade: for example, \(\delta_j\ge c\,4^{-j}\) with \(c>0\) is impossible on every leg.
3. Conversely \(y=-rv\) satisfies \(r^2\dot y=H-g^2-y^2\). If \(A^2\le H-g^2\le B^2\) and \(0<A\le y(a)\le B\), then \(A\le y\le B\) while the hypotheses persist. Indeed, \((y-A)'+(y+A)(y-A)/r^2\ge0\), and the corresponding expression for \(y-B\) is nonpositive; use positive integrating factors. Since \((r^2)'=-2y\), a crossing from \(r_j\) to \(r_j/2\) then takes between \(3r_j^2/(8B)\) and \(3r_j^2/(8A)\). The missing hypothesis is the **signed pressure estimate along the evolving circle**.

**What the pressure kernel controls.** Use the classical Newton pressure, with \(\Gamma(x)=1/(4\pi|x|)\) and \(p=\partial_i\partial_j\Gamma*(U_iU_j)\). Away from the source, \(|D^3\Gamma(x)|\le C|x|^{-4}\), so the contribution to \(H\) from distances greater than \(d\) has absolute value at most \(Cr^3d^{-4}\|U\|_2^2\). Taking \(d=\sqrt r\) in unit initial-radius coordinates gives \(C r\|U\|_2^2\). This estimate supplies no sign in the remaining region.

There is an exact favorable sign for **one part** of that region's pressure. Write \(U=V+W e_\theta\), with \(V\) axisymmetric meridional. In \((U\cdot\nabla)U\), the mixed terms are axisymmetric azimuthal fields and have zero divergence. The pure swirl term is \(-F=-(W^2/\rho)e_\rho\). Hence \(\nabla p_{\rm sw}\) is the gradient projection of \(F\), and \(F-\nabla p_{\rm sw}\) is reconstructed by Biot–Savart from \(\operatorname{curl}F=\partial_z(W^2/\rho)e_\theta\). At \(x=(r,0,0)\), set \(Q=r^2+\rho^2-2r\rho\cos\theta+z^2\). The radial component of \(e_\theta\times(x-y)\) is \(-z\cos\theta\), and the volume factor \(\rho\) cancels \(1/\rho\). Therefore
\[
4\pi\left(\frac{W(r,0)^2}{r}-\partial_r p_{\rm sw}(r,0)\right)
=\int (-z\,\partial_z W^2)
  \frac{3r\rho\sin^2\theta}{Q^{5/2}}\,d\theta\,d\rho\,dz .
\]
Here the replacement of \(\cos\theta/Q^{3/2}\) by the displayed kernel follows by integrating \(\partial_\theta(\sin\theta/Q^{3/2})\) over the period. For smooth compact fields the singularity is locally integrable in this formula. In particular, \(z\partial_z W^2\le0\) implies \(H_{\rm sw}\le g^2\) on the midplane. It does **not** imply this for the full pressure.

Two explicit tests show where a stronger sign argument fails:

* **Swirl at exactly fixed energy.** Observe at \(r=1,z=0\). For a perturbation of \(W^2\) supported off the observation circle, angular integration of the swirl Hessian reduces it to \(\rho^{-1}\partial_\rho Q^{-1/2}\): the omitted term is \(\rho^{-2}\partial_\theta^2 Q^{-1/2}\) and integrates to zero. After cancellation with the volume factor, the radial pressure kernel is thus \((4\pi)^{-1}\partial_r\partial_\rho Q^{-1/2}\). Put \(\rho=1+d a,\ z=d b,\ \ell^2=a^2+b^2>0\). With the \(1/(4\pi)\) omitted, \(d^2\) times the angular integral tends to
  \[
  \int_{\mathbb R}\frac{\ell^2+u^2-3a^2}{(\ell^2+u^2)^{5/2}}\,du
  =\frac{2(b^2-a^2)}{\ell^4}.
  \]
  Indeed, substitute \(\theta=du\) on \([-\pi,\pi]\); the mixed derivative is bounded by \(4Q^{-3/2}\), and \(Q/d^2\gtrsim\ell^2+u^2\), giving domination on each fixed annulus. Write \((a,b)=\ell(\cos\phi,\sin\phi)\). Changing \(W^2\) there by \(\chi(\ell)\cos(2\phi)\) changes the energy by **exactly zero**, since \(\int_0^{2\pi}(1+d\ell\cos\phi)\cos(2\phi)\,d\phi=0\). The limiting pressure change, including the Newton factor and area element, is instead \(-\tfrac12\int\chi(\ell)\,d\ell/\ell\). Choose a nonnegative nonzero smooth \(\chi\) supported in \(1<\ell<3/2\). On \(N\) sufficiently small disjoint dyadic annuli, add these changes with amplitude \(+N^{-1/2}\) or \(-N^{-1/2}\) to a compact smooth swirl whose square is one on the tube. Taking the positive square root there is smooth for large \(N\). Each unscaled pressure contribution has the same sign and magnitude bounded away from zero by the limit, so the total pressure change has magnitude at least \(c\sqrt N\) with either sign. Every finite construction leaves the original field unchanged near the circle and preserves its energy. A fixed axisymmetric meridional field, including one giving an inward initial velocity there, can be retained since it contributes no mixed pressure.
* **Meridional pressure even with monotone swirl.** Center a meridional packet at \(\rho=1-dD,\ z=0\), put \(\xi=(\rho-1+dD)/d,\ \eta=z/d,\ \sigma=\xi^2+\eta^2\), and take streamfunction \(\psi=d\eta f(\sigma)\). Its velocity \((\partial_z\psi,-\partial_\rho\psi)/\rho=(A,B)/\rho\) is exactly solenoidal, with \(A=f+2\eta^2 f'\), \(B=-2\xi\eta f'\). Use \(f(\sigma)=\exp[-\sigma/(h-\sigma)]\) for \(\sigma<h\), zero otherwise, with \(\sqrt h<|D|\). The packet is smooth, compact, reflection-symmetric, disjoint from the observation circle, uniformly bounded in speed, and has squared \(L^2\) norm \(O(d^2)\). Its pressure satisfies
  \[
  \lim_{d\downarrow0}d\,\partial_r p_{\rm pkt}(1,0)
  =-\frac{h}{4D^3}.
  \]
  To obtain the coefficient, substitute \(\theta=du\) in the third-derivative Newton kernel. The normal separation tends in scaled coordinates to \((X,Z)=(D-\xi,-\eta)\); the scaled integrand is dominated by \(C(1+u^2)^{-2}\) because the normal gap is at least \(|D|-\sqrt h\). Integrating the limiting kernel in \(u\) gives \(\partial_X(A\partial_X+B\partial_Z)^2[-\log(X^2+Z^2)/(4\pi)]\), with \(A,B\) held fixed. This equals \(-\pi^{-1}\operatorname{Re}[(A+iB)^2/(D-w)^3]\), \(w=\xi+i\eta\). Now \(A+iB=f+(\sigma-w^2)f'\). On \(|w|=\sqrt\sigma<|D|\) the angular mean of the quotient is its constant term \((f+\sigma f')^2/D^3\). The coefficient is therefore \(-D^{-3}\int_0^h(f+\sigma f')^2d\sigma\). Subtracting \((\sigma f^2)'\) leaves \(\sigma^2(f')^2\) with no boundary contribution. Setting \(t=\sigma/(h-\sigma)\) gives \(h\int_0^\infty t^2e^{-2t}dt=h/4\). For \(h=1/4\) the inner and outer packets thus give **\(-1/16\) and \(+1/16\)** respectively. A fixed smooth background cannot cancel the \(d^{-1}\) term: in the mixed pressure one may subtract its constant value at the observation point by solenoidality of the packet. The remaining mixed integral is bounded by \(C\int_{\rm packet}|x-y|^{-3}dy=O(1)\), since this is at most \(Cd^2\int_{-\pi}^{\pi}(d^2+\theta^2)^{-3/2}d\theta\). In particular the swirl can remain fixed and vertically monotone while the full initial \(H-g^2\) has either sign.

Thus an energy-only pressure trap is a dead end. The dyadic budget remains a test for a *single* classical branch, but none of the packet constructions controls its pressure on even one complete crossing, let alone infinitely many.

**Compiled Lean declarations** from the radial-leg calculation, with their supporting structure:

```lean
namespace CirclePressure

theorem hasDerivAt_radialWork {r v : ℝ → ℝ} {t g H b : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v ((g ^ 2 - H) / r t ^ 3) t) (hpos : 0 < r t) :
    HasDerivAt (fun s => v s ^ 2 - b / r s ^ 2)
      (2 * v t * (g ^ 2 + b - H) / r t ^ 3) t := by
  convert (hv.pow 2).sub ((hasDerivAt_const t b).div (hr.pow 2)
    (pow_ne_zero 2 hpos.ne')) using 1 <;>
    dsimp <;> field_simp [hpos.ne'] <;> ring

structure RadialLeg (r v H : ℝ → ℝ) (g a b : ℝ) : Prop where
  r_cont : ContinuousOn r (Icc a b)
  v_cont : ContinuousOn v (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 < r t
  vel : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t
  acc : ∀ t ∈ Ioo a b, HasDerivAt v ((g ^ 2 - H t) / r t ^ 3) t

variable {r v H : ℝ → ℝ} {g a b : ℝ}

theorem RadialLeg.work_step (L : RadialLeg r v H g a b) (hab : a < b) (k : ℝ) :
    ∃ c ∈ Ioo a b,
      (v b ^ 2 - k / r b ^ 2) - (v a ^ 2 - k / r a ^ 2) =
        (2 * v c * (g ^ 2 + k - H c) / r c ^ 3) * (b - a) := by
  let F := fun t => v t ^ 2 - k / r t ^ 2
  have hC : ContinuousOn F (Icc a b) :=
    (L.v_cont.pow 2).sub (continuousOn_const.div (L.r_cont.pow 2)
      (fun t ht => pow_ne_zero 2 (L.pos t ht).ne'))
  have hD : ∀ t ∈ Ioo a b, HasDerivAt F
      (2 * v t * (g ^ 2 + k - H t) / r t ^ 3) t := by
    intro t ht
    have hpos := L.pos t ⟨ht.1.le, ht.2.le⟩
    convert ((L.acc t ht).pow 2).sub ((hasDerivAt_const t k).div
      ((L.vel t ht).pow 2) (pow_ne_zero 2 hpos.ne')) using 1 <;>
      dsimp [F] <;> field_simp [hpos.ne'] <;> ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F _ hab hC hD
  exact ⟨c, hc, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp he.symm⟩

theorem RadialLeg.dyadic_pressure_sample (L : RadialLeg r v H g a b)
    (hab : a < b) (half : r a = 2 * r b) (inward : ∀ t ∈ Ioo a b, v t < 0) :
    ∃ c ∈ Ioo a b, 3 * (H c - g ^ 2) =
      4 * (r b * v b) ^ 2 - (r a * v a) ^ 2 := by
  let k := (4 * (r b * v b) ^ 2 - (r a * v a) ^ 2) / 3
  have hb := L.pos b ⟨hab.le, le_rfl⟩
  have hEnd : (v b ^ 2 - k / r b ^ 2) - (v a ^ 2 - k / r a ^ 2) = 0 := by
    dsimp [k]
    rw [half]
    field_simp [hb.ne'] <;> ring
  obtain ⟨c, hc, he⟩ := L.work_step hab k
  have hr := L.pos c ⟨hc.1.le, hc.2.le⟩
  have hz := (mul_eq_zero.mp (he.symm.trans hEnd)).resolve_right
    (sub_ne_zero.mpr hab.ne')
  have hn := ((div_eq_iff (pow_ne_zero 3 hr.ne')).mp hz).trans (zero_mul _)
  have hk := (mul_eq_zero.mp hn).resolve_left
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (inward c hc).ne)
  refine ⟨c, hc, ?_⟩
  dsimp [k] at hk
  linarith only [hk]

theorem dyadic_deficit_budget (τ δ : ℕ → ℝ)
    (legs : ∀ n, RadialLeg r v H g (τ n) (τ (n + 1)))
    (ordered : ∀ n, τ n < τ (n + 1))
    (half : ∀ n, r (τ n) = 2 * r (τ (n + 1)))
    (inward : ∀ n, ∀ t ∈ Ioo (τ n) (τ (n + 1)), v t < 0)
    (deficit : ∀ n, ∀ t ∈ Ioo (τ n) (τ (n + 1)), H t ≤ g ^ 2 - δ n)
    (N : ℕ) :
    3 * (∑ j ∈ Finset.range N, (4 : ℝ) ^ j * δ j) +
      (4 : ℝ) ^ N * (r (τ N) * v (τ N)) ^ 2 ≤ (r (τ 0) * v (τ 0)) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc, he⟩ :=
      (legs n).dyadic_pressure_sample (ordered n) (half n) (inward n)
    have hstep : 3 * δ n + 4 * (r (τ (n + 1)) * v (τ (n + 1))) ^ 2 ≤
        (r (τ n) * v (τ n)) ^ 2 := by
      linarith only [he, deficit n c hc]
    have hscale := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (4 : ℝ) ^ n by positivity)
    rw [Finset.sum_range_succ, pow_succ (4 : ℝ) n]
    nlinarith only [ih, hscale]

end CirclePressure
```
