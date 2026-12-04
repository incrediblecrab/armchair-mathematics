REPORT: Neither `answer_P` nor `answer_notP` is proved. The shrinking-core calculation gives a **necessary signed flux**, not a contradiction. If the cutoff moment returns on \([a,b]\), and an equatorial plateau \(\Gamma\ge g\ge0\) persists on \(c\le R\le d\), \(0<c<d\), for a log-time subinterval of length \(\Delta s\) where \(\chi(R,0)=1\), then
\[
\int_a^b\!\int \nabla\chi\cdot
 \left[(V+y/2)m-e_Z\,\frac{F(\Gamma)}{R^3}\right]\,dR\,dZ\,ds
\ \ge\ \frac{\Delta s\,F(g)}2\left(c^{-2}-d^{-2}\right).
\]
The bound is positive when \(\Delta s>0\) and \(F(g)>0\). The plateau need not last for the entire return interval. The equatorial boundary condition needed here is \( (V^Z+Z/2)m=0\) at \(Z=0\), as holds for a reflection-symmetric flow with \(u^z(r,0,t)=0\). Without this condition there is an additional equatorial advective flux.

**Derivation.** For a smooth axisymmetric flow, write \(D_t=\partial_t+u^r\partial_r+u^z\partial_z\). The cylindrical equations \(D_t\Gamma=0\) and \(D_t(\omega^\theta/r)=r^{-4}\partial_z\Gamma^2\) give
\[
D_t\omega^\theta=(u^r/r)\omega^\theta+r^{-3}\partial_z\Gamma^2.
\]
Set \(B=V+y/2\), \(W=\epsilon\omega^\theta\), and use \(\Gamma\) also for its pullback. Since \(dt/ds=\epsilon\) and \(\partial_s(\sqrt\epsilon\,y)=-\sqrt\epsilon\,y/2\) at fixed \(y\), the operator \(\mathcal D=\partial_s+B\cdot\nabla_y\) acts on pulled-back fields as \(\epsilon D_t\). Thus
\[
\mathcal D\Gamma=0,\qquad
\mathcal DW=(B^R/R-3/2)W+R^{-3}\partial_Z\Gamma^2.
\]
Incompressibility gives \(\operatorname{div}_y V=-V^R/R\), so \(\operatorname{div}_y B=3/2-B^R/R\). This cancels the zeroth-order term in the equation for \(m=Wf(\Gamma)\). Using \(F'(g)=2gf(g)\) gives the planar conservation law
\[
\partial_s m+\operatorname{div}_y\mathcal J=0,\qquad
\mathcal J=Bm-e_Z F(\Gamma)/R^3 .
\]
The measure is \(dR\,dZ\), with **no** additional factor \(R\).

Take a box containing the support of \(\chi\), with \(\chi\) zero on its top and outer radial side. At the axis \(\Gamma=0\); because \(f\) vanishes near zero and \(F(0)=0\), both \(m\) and the swirl current vanish near the axis on a compact box at fixed time. The bottom outward normal is \(-e_Z\), so its outward flux is \(+F(\Gamma(R,0))/R^3\) under the stated equatorial condition. Multiplication by \(\chi\) and integration by parts now give
\[
M'(s)+Q(s)=J(s),\quad
M=\int\chi m,\quad Q=\int_0^\infty\chi(R,0)\frac{F(\Gamma(R,0))}{R^3}\,dR,\quad
J=\int\nabla\chi\cdot\mathcal J .
\]
For \(f\ge0\), \(F(h)=\int_0^h2yf(y)\,dy\) is nonnegative for either sign of \(h\) and nondecreasing for \(h\ge0\). Hence \(Q\ge0\) throughout \([a,b]\), and during the plateau \(Q\ge F(g)\int_c^d R^{-3}\,dR\). Integrating \(M'=J-Q\) and using \(M(b)=M(a)\) proves the bound.

**Why recurrence does not contradict the balance.** In the affine core, \(V=(-R/2,Z)\), \(\Gamma=\gamma R^2\), and \(W=m=0\). Nevertheless \(\mathcal J_Z=-F(\gamma R^2)/R^3\). It is independent of \(Z\), so integration of \(\partial_Z\chi\,\mathcal J_Z\) up each column gives exactly \(\chi(R,0)F(\gamma R^2)/R^3\). Thus \(J=Q\) with *zero advective contribution*, even when the lower bound is positive. More generally, for a product cutoff \(\chi=\psi(R)\eta(Z)\) with \(\eta(0)=1,\eta(H)=0\), the equatorial loss minus the vertical swirl contribution at radius \(R>0\) is exactly
\[
\frac{\psi(R)}{R^3}\int_0^H(-\eta'(Z))
 \bigl[F(\Gamma(R,0))-F(\Gamma(R,Z))\bigr]\,dZ .
\]
It is this **contrast**, not the plateau value alone, that must be paid by advection after integrating over radius and a return interval. The affine field has infinite energy and supplies no admissible counterexample. No estimate obtained here controls that contrast and the advective current along one finite-energy Euler evolution, or forces such an evolution to exhibit recurrent plateaus. The line gives a test for a proposed exterior, but recurrence alone cannot settle either direction.

**Lean record.** Turns 2 and 7 compiled without `sorry`; the cylindrical reduction above is analytic, while the Lean results start from the displayed scalar differential and boundary hypotheses, not from `EulerGlobalSol`. The checked text follows, with the shared `annular_flux` included once.

```lean
namespace ShrinkingSwirl

theorem local_current
    {B C W G : ℝ → ℝ → ℝ → ℝ} {f F : ℝ → ℝ}
    {r z s br cz wr wz ws gr gz gs df : ℝ}
    (hB : HasDerivAt (fun x => B x z s) br r)
    (hC : HasDerivAt (fun x => C r x s) cz z)
    (hwR : HasDerivAt (fun x => W x z s) wr r)
    (hwZ : HasDerivAt (fun x => W r x s) wz z)
    (hwS : HasDerivAt (W r z) ws s)
    (hgR : HasDerivAt (fun x => G x z s) gr r)
    (hgZ : HasDerivAt (fun x => G r x s) gz z)
    (hgS : HasDerivAt (G r z) gs s)
    (hf : HasDerivAt f df (G r z s))
    (hF : HasDerivAt F (2 * G r z s * f (G r z s)) (G r z s))
    (hdiv : br + cz = 3 / 2 - B r z s / r)
    (hG : gs + B r z s * gr + C r z s * gz = 0)
    (hW : ws + B r z s * wr + C r z s * wz =
      (B r z s / r - 3 / 2) * W r z s + 2 * G r z s * gz / r ^ 3) :
    let m := fun R Z t => W R Z t * f (G R Z t)
    deriv (m r z) s +
      deriv (fun R => B R z s * m R z s) r +
      deriv (fun Z => C r Z s * m r Z s - F (G r Z s) / r ^ 3) z = 0 := by
  dsimp only
  have ht := (hwS.mul (hf.comp s hgS)).deriv
  have hr := (hB.mul (hwR.mul (hf.comp r hgR))).deriv
  have hz := ((hC.mul (hwZ.mul (hf.comp z hgZ))).sub
    ((hF.comp z hgZ).div_const (r ^ 3))).deriv
  change deriv (fun t => W r z t * f (G r z t)) s = _ at ht
  change deriv (fun R => B R z s * (W R z s * f (G R z s))) r = _ at hr
  change deriv (fun Z => C r Z s * (W r Z s * f (G r Z s)) -
    F (G r Z s) / r ^ 3) z = _ at hz
  rw [ht, hr, hz]
  dsimp only [Pi.mul_apply, Function.comp_apply]
  linear_combination
    f (G r z s) * hW + W r z s * df * hG + W r z s * f (G r z s) * hdiv

theorem affine_column {χ dχ : ℝ → ℝ} {H k : ℝ}
    (hd : ∀ Z ∈ uIcc 0 H, HasDerivAt χ (dχ Z) Z)
    (hi : IntervalIntegrable dχ volume 0 H) (htop : χ H = 0) :
    (∫ Z in 0..H, dχ Z * (-k)) = χ 0 * k := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, htop]
  ring

theorem returning_moment {M J Q : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hm : ∀ s ∈ uIcc a b, HasDerivAt M (J s - Q s) s)
    (iJ : IntervalIntegrable J volume a b) (iQ : IntervalIntegrable Q volume a b)
    (hret : M b = M a) (hQ : ∀ s ∈ Icc a b, L ≤ Q s) :
    (b - a) * L ≤ ∫ s in a..b, J s := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hm (iJ.sub iQ)
  rw [intervalIntegral.integral_sub iJ iQ, hret, sub_self] at he
  have hb : (∫ _s in a..b, L) ≤ ∫ s in a..b, Q s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const iQ hQ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  linarith

noncomputable abbrev boxMeasure (L H : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 H))

theorem integrable_box {L H : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L ×ˢ Icc 0 H)) :
    Integrable w (boxMeasure L H) := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc) hw).mono_set
      (fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, ⟨hy.2.1.le, hy.2.2⟩⟩)

private theorem box_ae (L H : ℝ) :
    ∀ᵐ y ∂boxMeasure L H, y ∈ Icc 0 L ×ˢ Icc 0 H := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  apply (ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioc)).mono
  exact fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, ⟨hy.2.1.le, hy.2.2⟩⟩

private theorem slice_FTC {u du : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ r ∈ Icc 0 L, HasDerivAt u (du r) r)
    (hc : ContinuousOn du (Icc 0 L)) :
    (∫ r in Ioc 0 L, du r) = u L - u 0 := by
  rw [← intervalIntegral.integral_of_le hL]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [uIcc_of_le hL] using hd
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hL] using hc

theorem cutoff_divergence {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    {P Q X Y : ℝ × ℝ → ℝ}
    (cx : ContinuousOn X (Icc 0 L ×ˢ Icc 0 H))
    (cy : ContinuousOn Y (Icc 0 L ×ˢ Icc 0 H))
    (dx : ∀ r ∈ Icc 0 L, ∀ z ∈ Icc 0 H,
      HasDerivAt (fun q => P (q,z)) (X (r,z)) r)
    (dy : ∀ r ∈ Icc 0 L, ∀ z ∈ Icc 0 H,
      HasDerivAt (fun q => Q (r,q)) (Y (r,z)) z)
    (sides : ∀ z ∈ Icc 0 H, P (L,z) = P (0,z))
    (top : ∀ r ∈ Icc 0 L, Q (r,H) = 0) :
    (∫ y, X y + Y y ∂boxMeasure L H) = -(∫ r in 0..L, Q (r,0)) := by
  have ix := integrable_box cx
  have iy := integrable_box cy
  have sx (z : ℝ) (hz : z ∈ Icc 0 H) : (∫ r in Ioc 0 L, X (r,z)) = 0 := by
    have hc : ContinuousOn (fun r => X (r,z)) (Icc 0 L) :=
      cx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hz⟩)
    rw [slice_FTC hL (fun r hr => dx r hr z hz) hc, sides z hz, sub_self]
  have sy (r : ℝ) (hr : r ∈ Icc 0 L) :
      (∫ z in Ioc 0 H, Y (r,z)) = -Q (r,0) := by
    have hc : ContinuousOn (fun z => Y (r,z)) (Icc 0 H) :=
      cy.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hr,hz⟩)
    rw [slice_FTC hH (fun z hz => dy r hr z hz) hc, top r hr, zero_sub]
  have ex : (∫ y, X y ∂boxMeasure L H) = 0 := calc
    _ = ∫ r in Ioc 0 L, ∫ z in Ioc 0 H, X (r,z) := integral_prod _ ix
    _ = ∫ z in Ioc 0 H, ∫ r in Ioc 0 L, X (r,z) :=
      integral_integral_swap (f := fun r z => X (r,z)) ix
    _ = ∫ _z in Ioc 0 H, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc (fun z hz => sx z ⟨hz.1.le,hz.2⟩)
    _ = 0 := by simp
  rw [integral_add ix iy, ex, zero_add]
  calc
    _ = ∫ r in Ioc 0 L, ∫ z in Ioc 0 H, Y (r,z) := integral_prod _ iy
    _ = ∫ r in Ioc 0 L, -Q (r,0) :=
      setIntegral_congr_fun measurableSet_Ioc (fun r hr => sy r ⟨hr.1.le,hr.2⟩)
    _ = _ := by rw [intervalIntegral.integral_of_le hL, integral_neg]

theorem compact_moment_rate {μ : Measure (ℝ × ℝ)}
    (ic : ∀ b : ℝ, Integrable (fun _ : ℝ × ℝ => b) μ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {N D : ℝ → ℝ × ℝ → ℝ} (cN : ∀ t, Continuous (N t))
    (cD : Continuous (Function.uncurry D))
    (hd : ∀ t y, y ∈ K → HasDerivAt (fun s => N s y) (D t y) t) (s : ℝ) :
    HasDerivAt (fun t => ∫ y, N t y ∂μ) (∫ y, D s y ∂μ) s := by
  let I := Icc (s - 1) (s + 1)
  have hn : I ∈ nhds s :=
    Icc_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith)
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨B,hB⟩ := ((hI.prod hK).image cD.norm).bddAbove
  obtain ⟨C,hC⟩ := (hK.image (cN s).norm).bddAbove
  have iN : Integrable (N s) μ := (ic C).mono' (cN s).aestronglyMeasurable
    (hμ.mono (fun y hy => hC ⟨y,hy,rfl⟩))
  have cd : Continuous (D s) := cD.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := N) (F' := D) (bound := fun _ => B) hn
    (Filter.Eventually.of_forall (fun t => (cN t).aestronglyMeasurable)) iN
    cd.aestronglyMeasurable ?_ (ic B) ?_).2
  · exact hμ.mono (fun y hy t ht => hB ⟨(t,y), ⟨ht,hy⟩, rfl⟩)
  · exact hμ.mono (fun y hy t _ => hd t y hy)

theorem cutoff_moment_balance {L H s : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    {χ χR χZ J K JR KZ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {m mt : ℝ → ℝ × ℝ → ℝ}
    (cχ : Continuous χ) (cχR : Continuous χR) (cχZ : Continuous χZ)
    (cJ : Continuous J) (cK : Continuous K) (cJR : Continuous JR) (cKZ : Continuous KZ)
    (cm : ∀ t, Continuous (m t)) (cmt : Continuous (Function.uncurry mt))
    (dm : ∀ t y, y ∈ Icc 0 L ×ˢ Icc 0 H →
      HasDerivAt (fun u => m u y) (mt t y) t)
    (dχR : ∀ r z, HasDerivAt (fun x => χ (x,z)) (χR (r,z)) r)
    (dχZ : ∀ r z, HasDerivAt (fun x => χ (r,x)) (χZ (r,z)) z)
    (dJ : ∀ r z, HasDerivAt (fun x => J (x,z)) (JR (r,z)) r)
    (dK : ∀ r z, HasDerivAt (fun x => K (r,x)) (KZ (r,z)) z)
    (law : ∀ y ∈ Icc 0 L ×ˢ Icc 0 H, mt s y + JR y + KZ y = 0)
    (sides : ∀ z ∈ Icc 0 H, χ (L,z) * J (L,z) = χ (0,z) * J (0,z))
    (top : ∀ r ∈ Icc 0 L, χ (r,H) * K (r,H) = 0)
    (bottom : ∀ r ∈ Icc 0 L, χ (r,0) * K (r,0) = -q r) :
    HasDerivAt (fun t => ∫ y, χ y * m t y ∂boxMeasure L H)
      ((∫ y, χR y * J y + χZ y * K y ∂boxMeasure L H) - ∫ r in 0..L, q r) s := by
  let X := fun y => χR y * J y + χ y * JR y
  let Y := fun y => χZ y * K y + χ y * KZ y
  let A := fun y => χR y * J y + χZ y * K y
  have cx : Continuous X := (cχR.mul cJ).add (cχ.mul cJR)
  have cy : Continuous Y := (cχZ.mul cK).add (cχ.mul cKZ)
  have ca : Continuous A := (cχR.mul cJ).add (cχZ.mul cK)
  have hdiv := cutoff_divergence hL hH
    (P := fun y => χ y * J y) (Q := fun y => χ y * K y)
    cx.continuousOn cy.continuousOn
    (fun r _ z _ => (dχR r z).mul (dJ r z))
    (fun r _ z _ => (dχZ r z).mul (dK r z)) sides top
  have hb : (∫ r in 0..L, χ (r,0) * K (r,0)) = ∫ r in 0..L, -q r :=
    intervalIntegral.integral_congr (fun r hr => bottom r (by simpa only [uIcc_of_le hL] using hr))
  rw [hb, intervalIntegral.integral_neg, neg_neg] at hdiv
  have hid : (∫ y, χ y * mt s y ∂boxMeasure L H) =
      (∫ y, A y ∂boxMeasure L H) - ∫ r in 0..L, q r := calc
    _ = ∫ y, A y - (X y + Y y) ∂boxMeasure L H := by
      apply integral_congr_ae
      filter_upwards [box_ae L H] with y hy
      dsimp only [A, X, Y]
      linear_combination χ y * law y hy
    _ = (∫ y, A y ∂boxMeasure L H) - ∫ y, X y + Y y ∂boxMeasure L H :=
      integral_sub (integrable_box ca.continuousOn) (integrable_box (cx.add cy).continuousOn)
    _ = _ := by rw [hdiv]
  change HasDerivAt (fun t => ∫ y, χ y * m t y ∂boxMeasure L H)
    ((∫ y, A y ∂boxMeasure L H) - ∫ r in 0..L, q r) s
  rw [← hid]
  exact compact_moment_rate (μ := boxMeasure L H)
    (N := fun t y => χ y * m t y) (D := fun t y => χ y * mt t y)
    (fun _ => integrable_box continuousOn_const) (isCompact_Icc.prod isCompact_Icc)
    (box_ae L H) (fun t => cχ.mul (cm t)) ((cχ.comp continuous_snd).mul cmt)
    (fun t y hy => (dm t y hy).const_mul (χ y)) s

theorem cap_contrast {η dη U : ℝ → ℝ} {H A : ℝ}
    (hη : ∀ z ∈ uIcc 0 H, HasDerivAt η (dη z) z)
    (iη : IntervalIntegrable dη volume 0 H)
    (iU : IntervalIntegrable (fun z => (-dη z) * U z) volume 0 H)
    (h0 : η 0 = 1) (hH : η H = 0) :
    A - (∫ z in 0..H, (-dη z) * U z) =
      ∫ z in 0..H, (-dη z) * (A - U z) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hη iη
  rw [hH, h0, zero_sub] at he
  calc
    _ = (∫ z in 0..H, (-dη z) * A) - ∫ z in 0..H, (-dη z) * U z := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, he]
      ring
    _ = ∫ z in 0..H, ((-dη z) * A - (-dη z) * U z) :=
      (intervalIntegral.integral_sub (iη.neg.mul_const A) iU).symm
    _ = _ := intervalIntegral.integral_congr (fun z _ => (mul_sub _ _ _).symm)

theorem annular_flux {φ : ℝ → ℝ} {c d A : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hi : IntervalIntegrable φ volume c d)
    (hl : ∀ R ∈ Icc c d, A / R ^ 3 ≤ φ R) :
    A / 2 * (1 / c ^ 2 - 1 / d ^ 2) ≤ ∫ R in c..d, φ R := by
  let K := fun R : ℝ => (-(A / 2)) / R ^ 2
  have pos (R : ℝ) (hR : R ∈ uIcc c d) : 0 < R := by
    rw [uIcc_of_le hcd] at hR
    exact hc.trans_le hR.1
  have hd (R : ℝ) (hR : R ∈ uIcc c d) : HasDerivAt K (A / R ^ 3) R := by
    convert (hasDerivAt_const R (-(A / 2))).div ((hasDerivAt_id R).pow 2)
      (pow_ne_zero 2 (pos R hR).ne') using 1 <;>
      first | rfl | (dsimp; field_simp [(pos R hR).ne'] <;> ring)
  have cc : ContinuousOn (fun R : ℝ => A / R ^ 3) (uIcc c d) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun R hR => pow_ne_zero 3 (pos R hR).ne')
  calc
    _ = K d - K c := by dsimp [K]; ring
    _ = ∫ R in c..d, A / R ^ 3 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd cc.intervalIntegrable).symm
    _ ≤ _ := intervalIntegral.integral_mono_on hcd cc.intervalIntegrable hi hl

private theorem restrict_nonnegative_cost {w : ℝ → ℝ} {a c d b : ℝ}
    (cw : Continuous w) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hw : ∀ x ∈ Icc a b, 0 ≤ w x) :
    (∫ x in c..d, w x) ≤ ∫ x in a..b, w x := by
  have h₁ : (∫ x in a..c, w x) + (∫ x in c..d, w x) = ∫ x in a..d, w x :=
    intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable a c)
      (cw.intervalIntegrable c d)
  have h₂ : (∫ x in a..d, w x) + (∫ x in d..b, w x) = ∫ x in a..b, w x :=
    intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable a d)
      (cw.intervalIntegrable d b)
  have hl : 0 ≤ ∫ x in a..c, w x :=
    intervalIntegral.integral_nonneg hac (fun x hx => hw x ⟨hx.1,hx.2.trans (hcd.trans hdb)⟩)
  have hr : 0 ≤ ∫ x in d..b, w x :=
    intervalIntegral.integral_nonneg hdb (fun x hx => hw x ⟨(hac.trans hcd).trans hx.1,hx.2⟩)
  linarith only [h₁, h₂, hl, hr]

theorem recurrent_plateau_cost {M J : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    {a u v b L c d A : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hdL : d ≤ L)
    (cq : Continuous (Function.uncurry q)) (iJ : IntervalIntegrable J volume a b)
    (hm : ∀ s ∈ uIcc a b, HasDerivAt M (J s - ∫ R in 0..L, q s R) s)
    (ret : M b = M a)
    (hn : ∀ s ∈ Icc a b, ∀ R ∈ Icc 0 L, 0 ≤ q s R)
    (plateau : ∀ s ∈ Icc u v, ∀ R ∈ Icc c d, A / R ^ 3 ≤ q s R) :
    (v - u) * (A / 2 * (1 / c ^ 2 - 1 / d ^ 2)) ≤ ∫ s in a..b, J s := by
  let Q := fun s => ∫ R in 0..L, q s R
  have cs (s : ℝ) : Continuous (q s) := cq.comp (continuous_const.prodMk continuous_id)
  have cQ : Continuous Q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) (s := fun _ : ℝ => L) cq continuous_const
  have hQ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ Q s :=
    intervalIntegral.integral_nonneg (hc.le.trans (hcd.trans hdL)) (hn s hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hm (iJ.sub (cQ.intervalIntegrable a b))
  change (∫ s in a..b, J s - Q s) = M b - M a at he
  rw [intervalIntegral.integral_sub iJ (cQ.intervalIntegrable a b), ret, sub_self] at he
  have hlow : (∫ _s in u..v, A / 2 * (1 / c ^ 2 - 1 / d ^ 2)) ≤ ∫ s in u..v, Q s := by
    apply intervalIntegral.integral_mono_on huv intervalIntegrable_const (cQ.intervalIntegrable u v)
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hau.trans hs.1, hs.2.trans hvb⟩
    exact (annular_flux hc hcd ((cs s).intervalIntegrable c d) (plateau s hs)).trans
      (restrict_nonnegative_cost (cs s) hc.le hcd hdL (hn s hs'))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  exact hlow.trans ((restrict_nonnegative_cost cQ hau huv hvb hQ).trans (by linarith only [he]))

end ShrinkingSwirl
```
