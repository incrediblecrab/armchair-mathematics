REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** Flux averaging gives a conditional lower bound on each doubling time. It does not give a divergent sum for a fixed admissible Euler datum. The obstruction is not just that the selected flux might vanish: there is a model with **the same positive flux on every leg, zero curvature cost, and zero \(\operatorname{div}\xi\) cost**, for which the exact averaged length budget is summable. The model satisfies Euler on the selected tubes, but not globally with finite energy. It is not a blowup example for `Problem.P`.

### The length and flux budgets

Work on a classical flow interval \([a,b]\) with \(\Omega(b)=2\Omega(a)>0\), where \(\Omega=\|\omega\|_\infty\). Choose a final vortex-line segment through a maximizer and pull it back by the flow. On neighboring lines allow the anchor strength to be only \(\theta\Omega(b)\). All the following comparisons are on tubes where \(\omega\ne0\).

1. Write \(\xi=\omega/|\omega|\). Since \(\operatorname{div}\omega=0\), final arclength \(s\) satisfies \(\partial_s\log|\omega|=-\operatorname{div}\xi\). If the integral of \(|\operatorname{div}\xi|\) between the anchor and each point of the segment is at most \(B\), then \(|\omega_b|\ge\theta\Omega(b)e^{-B}\) throughout. The absolute value makes this valid on either side of an interior maximizer.
2. In earlier arclength \(q\), the transported tangent \(\partial_q X\) and the vorticity both solve \(D_tY=(\nabla v)Y\). Initially \(\partial_qX=\omega_a/|\omega_a|\), so \(ds_b/dq=|\omega_b|/|\omega_a|\). Consequently
   \[
   L_y(b)\ge 2\theta e^{-B} L_y(a)
   \]
   for each selected line \(y\). This only certifies a positive gain when \(c:=2\theta e^{-B}-1>0\). Continuity lets one shorten a segment to reduce \(B\); it does not preserve a lower bound on its length or its neighboring flux when doing so.
3. For any material parametrization, \(\partial_t|\partial_qX|=\partial_q v\cdot\xi\). Integration by parts gives
   \[
   L'_y=e_y-k_y,\qquad
   e_y=[v\cdot\xi]_{\rm lower}^{\rm upper},\qquad
   k_y=\int_{\text{line }y}v\cdot\partial_s\xi\,ds .
   \]
   Let \(d\nu\) be the positive vorticity flux measure on the material line labels, of total mass \(\Phi\). It is time independent by Cauchy transport and incompressibility. Integrating the line identity gives the **signed** balance
   \[
   \int (L_y(b)-L_y(a))\,d\nu
      =\int_a^b\int(e_y-k_y)\,d\nu\,dt .
   \]
   Thus if \(L_y(a)\ge\ell\) and the signed flux integral on the right is bounded above at each time by \(Q>0\), then
   \[
   b-a\ \ge\ \frac{c\Phi\ell}{Q}.
   \]
   The endpoint term has not disappeared. Dividing by \(\Phi\) just changes \(Q\) into an upper bound on the flux-*normalized* rate; energy alone does not supply that bound.

### A bound using volume energy rather than cap traces

Reparametrize by conserved vorticity-time \(q\), so \(\partial_qX=\omega\), \(q\in[0,S_y]\). In an injective tube chart the volume element is \(d\nu\,dq\): at the initial cross-section the Jacobian is the normal vorticity flux density; it is constant along \(q\) by \(\operatorname{div}\omega=0\), and constant under material transport by \(\operatorname{div}v=0\).

For each line select a unit vector \(n_y\), fixed in \(q\) and time. Set \(z(q)=n_y\cdot(X(y,q,b)-X(y,q,a))\). Suppose
\[
z'(q)=n_y\cdot(\omega_b-\omega_a)\ge h>0
\]
on the selected segments, evaluating the two vorticities at corresponding material points. This is a separate **direction** requirement. For example, if the final tangent stays within angle \(K<\pi/2\) of the anchor direction, one can take \(h=\Omega(a)(2\theta e^{-B}\cos K-1)\) when positive. A final total turning bound \(\int|\partial_s\xi|\,ds\le K\) suffices for that angle bound.

Integration by parts gives
\[
2\int_0^S(q-S/2)z(q)\,dq
=\int_0^S q(S-q)z'(q)\,dq\ge hS^3/6 .
\]
Since \(\int_0^S(q-S/2)^2\,dq=S^3/12\), Cauchy–Schwarz gives \(\int_0^S z^2\,dq\ge h^2 S^3/12\), sharp for \(z=h(q-S/2)\). On the other hand \(z=\int_a^b n_y\cdot v\,dt\) along the material path. Time Cauchy–Schwarz and volume preservation give \(\int z^2\,d\nu\,dq\le(b-a)^2 E\) for the kinetic-energy bound \(E\). Hence
\[
\boxed{\displaystyle b-a\ge h\sqrt{\frac{\int S_y^3\,d\nu(y)}{12E}}.}
\]
The cubic moment, not flux alone, is what enters. Equivalently, trying to remove endpoint traces with a weight \(\chi(0)=\chi(S)=0\) costs a derivative: \(\int\chi=\int(S/2-q)\chi'\), so \((\int\chi)^2\le(S^3/12)\int|\chi'|^2\), with equality for \(\chi\) proportional to \(q(S-q)\). In the weighted length balance the vector paired with velocity is \(\chi'\xi+\chi\,\partial_q\xi\); its squared norm is \(|\chi'|^2+\chi^2|\partial_q\xi|^2\) since \(|\xi|=1\).

Unbounded partial sums of the boxed lower bounds would exclude finite accumulation by telescoping. There is a concrete scale loss even before trying to prove such divergence. If the selected final segments have uniformly bounded length and flux and uniformly satisfy \(|\omega_b|\ge c_0\Omega(a)\), then \(S_y=\int ds/|\omega_b|\le L_y(b)/(c_0\Omega(a))\). Also \(h\le 3\Omega(a)\) by the triangle inequality. With the fixed global \(E\), the boxed *lower bound itself* is then at most \(C\Omega(a)^{-1/2}\), summable at successive doublings. This upper estimate on a lower bound is not an upper estimate on the actual elapsed time.

### Fixed-flux test of the exact signed balance

Put \(\varepsilon=1-t\) and take the affine field
\[
v=\varepsilon^{-1}(-x/2-\gamma y,\ \gamma x-y/2,\ z),\qquad \gamma>0 .
\]
It is divergence-free, \(\omega=(0,0,2\gamma/\varepsilon)\), and its material acceleration is \(-\nabla p\) with
\[
p=\varepsilon^{-2}\big[(1/4+\gamma^2)(x^2+y^2)/2-z^2\big].
\]
Indeed, if \(A\) is the displayed velocity matrix at \(\varepsilon=1\), the acceleration matrix is \((A+A^2)/\varepsilon^2=\operatorname{diag}(-1/4-\gamma^2,-1/4-\gamma^2,2)/\varepsilon^2\). The field on all of \(\mathbb R^3\) has infinite energy.

On the leg from \(\varepsilon=2e\) to \(e\), select the material cylinder having radius \(1\) and height \(Z=e\sqrt e\) at \(\varepsilon=1\). Its radius is \(\sqrt\varepsilon\), its height \(Z/\varepsilon\): the horizontal rotation does not affect the radial equation \(r'=-r/(2\varepsilon)\), and \(z'=z/\varepsilon\). The disk flux is the same \(\Phi=2\pi\gamma\) on **every** leg. The vortex lines are straight, \(B=0\), and every point is a maximizer. The length doubles from \(\sqrt e/2\) to \(\sqrt e\). The projected cap difference is exactly \(Z/\varepsilon^2\), with maximum \(1/\sqrt e\). Thus the sharp choice of \(Q\) in the signed-rate budget gives
\[
\frac{\Phi(\sqrt e-\sqrt e/2)}{\Phi/\sqrt e}=\frac e2,
\qquad \Delta t=e .
\]
For \(e=2^{-j-1}\) the budget sums to \(1/2\); the actual gaps sum to \(1\). The cylinders use the same disk labels but successively shorter axial intervals. Their energy is not diverging: divided by \(\pi\) it is
\[
Z\left(\frac{1/4+\gamma^2}{2\varepsilon}+\frac{Z^2}{3\varepsilon^4}\right).
\]
This follows by averaging \(r^2\) over the disk and \(z^2\) over the height. It is largest at the final time of the leg, where it equals \(\sqrt e((1/4+\gamma^2)/2+1/3)\).

One can also keep a **global energy bound** in this test if one relinquishes Euler *outside* the tubes. Here is the distinction explicitly. Construct a smooth compact solenoidal template \(U\) equal to \(Ax\) on \(|x|\le2\). For the rotational part take \(\gamma\chi(r)(-y,x,0)\), with \(0\le\chi\le1\), \(\chi=1\) on the core, and \(-1\le r\chi'\le0\), using a sufficiently wide transition in \(\log r\). Its curl has radial and polar components \(2\gamma\chi\cos\vartheta\) and \(-\gamma(2\chi+r\chi')\sin\vartheta\), hence norm at most \(2\gamma\). For \(D=\operatorname{diag}(-1/2,-1/2,1)\), take the compact strain to be the curl of \(-\eta(r)x\times Dx/3\), where \(\eta=1\) on a neighborhood of the entire rotation support. There it equals \(Dx\), since \(\nabla\times(x\times Dx)=-3Dx\), and has zero curl. In its outer transition its curl is bounded independently of \(\gamma\); choose \(2\gamma\) larger than that bound. The global curl maximum is then attained on the affine core.

Now \(v=\varepsilon^{-1/2}U(x/\sqrt\varepsilon)\) starts at one smooth compact admissible datum, has \(\|\omega\|_\infty=2\gamma/\varepsilon\), and has energy \(\sqrt\varepsilon\int|U|^2\) by change of variables. Every selected cylinder stays in the affine core through its leg: \(Z/\varepsilon\le\sqrt\varepsilon\) for \(\varepsilon\ge e\). Consequently all the computed tube identities still hold, now with bounded global energy. **This path cannot be a global Euler evolution even before \(t=1\)**: its nonzero energy strictly decreases, whereas testing smooth unforced Euler against the compactly supported velocity makes both spatial work integrals vanish by incompressibility. The compact-template assembly is an analytic argument, not a compiled `EulerGlobalSol` construction. The separate shear calculation in turn 13 was only kinematic: its transported line vector need not equal the velocity curl.

**Verdict.** The line gives a conditional continuation criterion and a test that it fails to be automatic, even at fixed positive flux. What is missing is an estimate on one *actual* finite-energy Euler branch that either controls the cap and curvature rates relative to the selected lengths, or forces sufficiently large coherent cubic moments across the doublings. The local balance and energy bound alone do neither.

### Reusable Lean proofs

Below is the Lean text of the principal successful estimates, inside `namespace Problem` as in the runner. The scalar line and measure-theoretic hypotheses are explicit: the proofs do not assume that a general `EulerGlobalSol` has already been converted into such a tube chart.

```lean
namespace VortexTube

theorem log_strength_cost {z d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s) :
    (∫ s in a..b, d s) = Real.log (z a / z b) ∧
      |Real.log (z a / z b)| ≤ ∫ s in a..b, |d s| := by
  have hlog (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun y => Real.log (z y)) (-(d s)) s := by
    convert (hline s hs).log (hz s hs).ne' using 1 <;>
      field_simp [(hz s hs).ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => Real.log (z s)) (f' := fun s => -(d s))
    hlog hd.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at he
  have hid : (∫ s in a..b, d s) = Real.log (z a / z b) := by
    rw [Real.log_div (hz a left_mem_uIcc).ne' (hz b right_mem_uIcc).ne']
    linarith only [he]
  refine ⟨hid, ?_⟩
  rw [← hid, abs_le]
  have h₁ : (∫ s in a..b, d s) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => le_abs_self (d s))
  have h₂ : (∫ s in a..b, -(d s)) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.neg.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => neg_le_abs (d s))
  rw [intervalIntegral.integral_neg] at h₂
  exact ⟨by linarith only [h₂], h₁⟩

theorem far_end_lower_bound {z d : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s)
    (hpeak : M ≤ z a) (hcost : (∫ s in a..b, |d s|) ≤ B) :
    M / Real.exp B ≤ z b := by
  have h := (le_abs_self (Real.log (z a / z b))).trans
    ((log_strength_cost hab hz hd hline).2.trans hcost)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos (hz a left_mem_uIcc) (hz b right_mem_uIcc))] at he
  apply (div_le_iff₀ (Real.exp_pos B)).2
  simpa only [mul_comm] using hpeak.trans ((div_le_iff₀ (hz b right_mem_uIcc)).1 he)

theorem pulled_length_ratio {z₀ z₁ d : ℝ → ℝ} {L Ω B M : ℝ}
    (hL : 0 ≤ L) (hΩ : 0 < Ω) (hM : 0 ≤ M)
    (hc₀ : ContinuousOn z₀ (uIcc 0 L))
    (hz₀ : ∀ q ∈ uIcc 0 L, 0 < z₀ q ∧ z₀ q ≤ Ω)
    (hz₁ : ∀ q ∈ uIcc 0 L, 0 < z₁ q)
    (hd : ContinuousOn d (uIcc 0 L))
    (hline : ∀ q ∈ uIcc 0 L, HasDerivAt z₁ (-(d q) * z₁ q) q)
    (hpeak : M ≤ z₁ 0)
    (hcost : ∀ q ∈ Icc 0 L, (∫ s in 0..q, |d s|) ≤ B) :
    M / (Ω * Real.exp B) * L ≤ ∫ q in 0..L, z₁ q / z₀ q := by
  have hc₁ : ContinuousOn z₁ (uIcc 0 L) :=
    fun q hq => (hline q hq).continuousAt.continuousWithinAt
  have hc := hc₁.div hc₀ (fun q hq => (hz₀ q hq).1.ne')
  have hp (q : ℝ) (hq : q ∈ Icc 0 L) : M / (Ω * Real.exp B) ≤ z₁ q / z₀ q := by
    have hsub : uIcc 0 q ⊆ uIcc 0 L := by
      rw [uIcc_of_le hq.1, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl hq.2
    have hq' := hsub right_mem_uIcc
    have hend := far_end_lower_bound hq.1 (fun s hs => hz₁ s (hsub hs))
      (hd.mono hsub) (fun s hs => hline s (hsub hs)) hpeak (hcost q hq)
    apply (le_div_iff₀ (hz₀ q hq').1).2
    calc
      M / (Ω * Real.exp B) * z₀ q ≤ M / (Ω * Real.exp B) * Ω :=
        mul_le_mul_of_nonneg_left (hz₀ q hq').2 (by positivity)
      _ = M / Real.exp B := by field_simp
      _ ≤ z₁ q := hend
  have hi : (∫ _q in 0..L, M / (Ω * Real.exp B)) ≤ ∫ q in 0..L, z₁ q / z₀ q :=
    intervalIntegral.integral_mono_on hL intervalIntegrable_const hc.intervalIntegrable hp
  calc
    M / (Ω * Real.exp B) * L = ∫ _q in 0..L, M / (Ω * Real.exp B) := by
      simp [intervalIntegral.integral_const, smul_eq_mul] <;> ring
    _ ≤ _ := hi

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem line_integration_by_parts
    {w ξ wq ξq : ℝ → X} {a b : ℝ}
    (hw : ∀ q ∈ uIcc a b, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc a b, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc a b))
    (cξ : ContinuousOn ξq (uIcc a b)) :
    (∫ q in a..b, Inner.inner ℝ (wq q) (ξ q)) =
      Inner.inner ℝ (w b) (ξ b) - Inner.inner ℝ (w a) (ξ a) -
        ∫ q in a..b, Inner.inner ℝ (w q) (ξq q) := by
  have hwc : ContinuousOn w (uIcc a b) :=
    fun q hq => (hw q hq).continuousAt.continuousWithinAt
  have hξc : ContinuousOn ξ (uIcc a b) :=
    fun q hq => (hξ q hq).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun q => Inner.inner ℝ (wq q) (ξ q)) (uIcc a b) :=
    cw.inner hξc
  have hk : ContinuousOn (fun q => Inner.inner ℝ (w q) (ξq q)) (uIcc a b) :=
    hwc.inner cξ
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => Inner.inner ℝ (w s) (ξ s))
        (Inner.inner ℝ (wq q) (ξ q) + Inner.inner ℝ (w q) (ξq q)) q := by
    simpa only [add_comm] using HasDerivAt.inner ℝ (hw q hq) (hξ q hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) hprod (hs.add hk).intervalIntegrable
  rw [intervalIntegral.integral_add hs.intervalIntegrable hk.intervalIntegrable] at he
  linarith only [he]

theorem tangent_norm_rate {Y : ℝ → X} {w : X} {t : ℝ}
    (hY : HasDerivAt Y w t) (hn : 0 < ‖Y t‖) :
    HasDerivAt (fun s => ‖Y s‖) (Inner.inner ℝ (Y t) w / ‖Y t‖) t := by
  have hd := hY.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  simp only [Real.sqrt_sq, norm_nonneg] at hd
  convert hd using 1
  field_simp [hn.ne'] <;> ring

theorem flux_length_balance {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] {a b : ℝ} (hab : a ≤ b)
    (L e k : A → ℝ → ℝ)
    (ha : Integrable (fun y => L y a) ν)
    (hb : Integrable (fun y => L y b) ν)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ uIcc a b, HasDerivAt (L y) (e y t - k y t) t)
    (hi : ∀ᵐ y ∂ν, IntervalIntegrable (fun t => e y t - k y t) volume a b)
    (hp : Integrable (Function.uncurry (fun y t => e y t - k y t))
      (ν.prod (volume.restrict (Ioc a b)))) :
    (∫ y, L y b ∂ν) - (∫ y, L y a ∂ν) =
      ∫ t in a..b, ∫ y, e y t - k y t ∂ν := by
  rw [← integral_sub hb ha, intervalIntegral.integral_of_le hab]
  calc
    (∫ y, L y b - L y a ∂ν) =
        ∫ y, (∫ t in Ioc a b, e y t - k y t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hd, hi] with y dy iy
      rw [← intervalIntegral.integral_of_le hab]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (dy) iy).symm
    _ = _ := integral_integral_swap hp

theorem doubling_time_budget {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {a b c ℓ Q : ℝ} (hab : a ≤ b)
    (hc : 0 ≤ c) (hQ : 0 < Q) (L₀ L₁ : A → ℝ) (e k : A → ℝ → ℝ)
    (h₀ : Integrable L₀ ν) (h₁ : Integrable L₁ ν)
    (hbase : ∀ᵐ y ∂ν, ℓ ≤ L₀ y)
    (hgain : ∀ᵐ y ∂ν, (1 + c) * L₀ y ≤ L₁ y)
    (hbal : (∫ y, L₁ y ∂ν) - (∫ y, L₀ y ∂ν) =
      ∫ t in a..b, ∫ y, e y t - k y t ∂ν)
    (hi : IntervalIntegrable (fun t => ∫ y, e y t - k y t ∂ν) volume a b)
    (hrate : ∀ t ∈ Icc a b, (∫ y, e y t - k y t ∂ν) ≤ Q) :
    c * (ν.real univ * ℓ) / Q ≤ b - a := by
  have hmass : ν.real univ * ℓ ≤ ∫ y, L₀ y ∂ν := by
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono_ae (integrable_const ℓ) h₀ hbase)
  have hg : (1 + c) * (∫ y, L₀ y ∂ν) ≤ ∫ y, L₁ y ∂ν := by
    simpa only [integral_const_mul] using
      (integral_mono_ae (h₀.const_mul (1 + c)) h₁ hgain)
  have ht : (∫ t in a..b, ∫ y, e y t - k y t ∂ν) ≤ ∫ _t in a..b, Q :=
    intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hrate
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  apply (div_le_iff₀ hQ).2
  calc
    c * (ν.real univ * ℓ) ≤ c * (∫ y, L₀ y ∂ν) :=
      mul_le_mul_of_nonneg_left hmass hc
    _ ≤ (∫ y, L₁ y ∂ν) - (∫ y, L₀ y ∂ν) := by linarith only [hg]
    _ ≤ (b - a) * Q := hbal ▸ ht

end VortexTube
```

The sharp cutoff estimate (turn 11):

```lean
namespace VortexTube

theorem centered_deriv (S q : ℝ) :
    HasDerivAt (fun x : ℝ => S / 2 - x) (-1) q := by
  convert (hasDerivAt_const q (S / 2)).sub (hasDerivAt_id q) using 1 <;>
    first | rfl | norm_num [Pi.sub_def, id]

theorem cutoff_moment {χ d : ℝ → ℝ} {S : ℝ}
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (h₀ : χ 0 = 0) (hS : χ S = 0) :
    (∫ q in 0..S, (S / 2 - q) * d q) = ∫ q in 0..S, χ q := by
  have cχ : ContinuousOn χ (uIcc 0 S) :=
    fun q hq => (hχ q hq).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun q : ℝ => (S / 2 - q) * d q) (uIcc 0 S) :=
    (continuousOn_const.sub continuousOn_id).mul cd
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt (fun x => (S / 2 - x) * χ x) ((S / 2 - q) * d q - χ q) q := by
    convert (centered_deriv S q).mul (hχ q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cm.sub cχ).intervalIntegrable
  rw [intervalIntegral.integral_sub cm.intervalIntegrable cχ.intervalIntegrable] at he
  simpa only [hS, h₀, mul_zero, sub_zero, sub_eq_zero] using he

theorem centered_second_moment (S : ℝ) :
    (∫ q in 0..S, (S / 2 - q) ^ 2) = S ^ 3 / 12 := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 S) :
      HasDerivAt (fun x : ℝ => (-1 / 3 : ℝ) * (S / 2 - x) ^ 3) ((S / 2 - q) ^ 2) q := by
    convert ((centered_deriv S q).pow 3).const_mul (-1 / 3 : ℝ) using 1 <;>
      first | rfl | (norm_num <;> ring)
  have hc : Continuous (fun q : ℝ => (S / 2 - q) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 S)]
  ring

theorem cutoff_efficiency {χ d : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (ha : χ 0 = 0) (hb : χ S = 0) :
    (∫ q in 0..S, χ q) ^ 2 ≤ S ^ 3 / 12 * ∫ q in 0..S, (d q) ^ 2 := by
  let A := ∫ q in 0..S, χ q
  let M := S ^ 3 / 12
  let m := fun q : ℝ => S / 2 - q
  have cm : ContinuousOn m (uIcc 0 S) := continuousOn_const.sub continuousOn_id
  have hm : 0 < M := by dsimp [M]; positivity
  have hmd : (∫ q in 0..S, m q * d q) = A := cutoff_moment hχ cd ha hb
  have hmm : (∫ q in 0..S, m q ^ 2) = M := centered_second_moment S
  let f := fun q => M ^ 2 * d q ^ 2
  let g := fun q => (2 * M * A) * (m q * d q)
  let h := fun q => A ^ 2 * m q ^ 2
  have cf : ContinuousOn f (uIcc 0 S) := continuousOn_const.mul (cd.pow 2)
  have cg : ContinuousOn g (uIcc 0 S) := continuousOn_const.mul (cm.mul cd)
  have ch : ContinuousOn h (uIcc 0 S) := continuousOn_const.mul (cm.pow 2)
  have hn : 0 ≤ ∫ q in 0..S, (f q - g q) + h q := by
    apply intervalIntegral.integral_nonneg hS.le
    intro q _
    dsimp [f, g, h]
    nlinarith only [sq_nonneg (M * d q - A * m q)]
  have iSub : IntervalIntegrable (fun q => f q - g q) volume 0 S :=
    cf.intervalIntegrable.sub cg.intervalIntegrable
  rw [intervalIntegral.integral_add iSub ch.intervalIntegrable,
    intervalIntegral.integral_sub cf.intervalIntegrable cg.intervalIntegrable] at hn
  dsimp only [f, g, h] at hn
  simp only [intervalIntegral.integral_const_mul, hmd, hmm] at hn
  change A ^ 2 ≤ M * ∫ q in 0..S, d q ^ 2
  by_contra! hbad
  nlinarith only [hn, mul_pos hm (sub_pos.mpr hbad)]

end VortexTube
```

The displacement and time estimates (turns 18–19):

```lean
namespace VortexTube

theorem endpoint_displacement_cost {z d : ℝ → ℝ} {S h : ℝ}
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hz : ∀ q ∈ uIcc 0 S, HasDerivAt z (d q) q)
    (cd : ContinuousOn d (uIcc 0 S))
    (hl : ∀ q ∈ Icc 0 S, h ≤ d q) :
    h ^ 2 * S ^ 3 / 12 ≤ ∫ q in 0..S, z q ^ 2 := by
  let m := fun q : ℝ => q - S / 2
  let w := fun q : ℝ => q * (S - q)
  let k := fun q : ℝ => z q - h * m q
  let F := fun q : ℝ => (h ^ 2 / 3) * m q ^ 3 - h * (w q * k q)
  let g := fun q : ℝ =>
    h ^ 2 * m q ^ 2 - h * ((S - 2 * q) * k q + w q * (d q - h))
  have dm (q : ℝ) : HasDerivAt m 1 q := (hasDerivAt_id q).sub_const (S / 2)
  have dw (q : ℝ) : HasDerivAt w (S - 2 * q) q := by
    have dn : HasDerivAt (fun x : ℝ => S - x) (-1) q := by
      convert (hasDerivAt_const q S).sub (hasDerivAt_id q) using 1 <;>
        first | rfl | norm_num [Pi.sub_def, id]
    convert (hasDerivAt_id q).mul dn using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hF (q : ℝ) (hq : q ∈ uIcc 0 S) : HasDerivAt F (g q) q := by
    have dk : HasDerivAt k (d q - h) q := by
      convert (hz q hq).sub ((dm q).const_mul h) using 1 <;> first | rfl | ring
    convert (((dm q).pow 3).const_mul (h ^ 2 / 3)).sub
      (((dw q).mul dk).const_mul h) using 1 <;>
      first | rfl | (simp only [g, Nat.cast_ofNat, Nat.reduceSub]; ring)
  have cz : ContinuousOn z (uIcc 0 S) :=
    fun q hq => (hz q hq).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc 0 S) := by
    dsimp [g, k, w, m]
    fun_prop
  have hi : (∫ q in 0..S, g q) ≤ ∫ q in 0..S, z q ^ 2 := by
    apply intervalIntegral.integral_mono_on hS cg.intervalIntegrable
      (cz.pow 2).intervalIntegrable
    intro q hq
    have hw := mul_nonneg (mul_nonneg hh (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)))
      (sub_nonneg.mpr (hl q hq))
    dsimp [g, k, w, m]
    nlinarith only [hw, sq_nonneg (z q - h * (q - S / 2))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF cg.intervalIntegrable] at hi
  calc
    h ^ 2 * S ^ 3 / 12 = F S - F 0 := by dsimp [F, m, w, k]; ring
    _ ≤ _ := hi

theorem projected_time_action {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (cw : ContinuousOn w (uIcc a b)) :
    (∫ t in a..b, w t) ^ 2 ≤ (b - a) * ∫ t in a..b, w t ^ 2 := by
  let m := (∫ t in a..b, w t) / (b - a)
  have cl : ContinuousOn (fun t => (2 * m) * w t) (uIcc a b) :=
    continuousOn_const.mul cw
  have cs : ContinuousOn (fun t => w t ^ 2) (uIcc a b) := cw.pow 2
  have cr : ContinuousOn (fun t => w t ^ 2 + m ^ 2) (uIcc a b) :=
    cs.add continuousOn_const
  have hv : (∫ t in a..b, (2 * m) * w t) ≤ ∫ t in a..b, w t ^ 2 + m ^ 2 :=
    intervalIntegral.integral_mono_on hab.le cl.intervalIntegrable cr.intervalIntegrable
      (fun t _ => by nlinarith only [sq_nonneg (w t - m)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add cs.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hv
  have hm : (∫ t in a..b, w t) = (b - a) * m := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  rw [hm] at hv ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hab.le)]

theorem tube_displacement_action {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (w : A → ℝ → ℝ) {a b E : ℝ} (hab : a < b)
    (cw : ∀ᵐ y ∂μ, ContinuousOn (w y) (uIcc a b))
    (iz : Integrable (fun y => (∫ t in a..b, w y t) ^ 2) μ)
    (ia : Integrable (fun y => ∫ t in a..b, w y t ^ 2) μ)
    (ip : Integrable (Function.uncurry (fun y t => w y t ^ 2))
      (μ.prod (volume.restrict (Ioc a b))))
    (it : IntervalIntegrable (fun t => ∫ y, w y t ^ 2 ∂μ) volume a b)
    (hE : ∀ t ∈ Icc a b, (∫ y, w y t ^ 2 ∂μ) ≤ E) :
    (∫ y, (∫ t in a..b, w y t) ^ 2 ∂μ) ≤ (b - a) ^ 2 * E := by
  have hp : ∀ᵐ y ∂μ, (∫ t in a..b, w y t) ^ 2 ≤ (b - a) * ∫ t in a..b, w y t ^ 2 :=
    cw.mono (fun y hy => projected_time_action hab hy)
  have hi : (∫ y, (∫ t in a..b, w y t) ^ 2 ∂μ) ≤
      (b - a) * ∫ y, (∫ t in a..b, w y t ^ 2) ∂μ := by
    simpa only [integral_const_mul] using (integral_mono_ae iz (ia.const_mul (b - a)) hp)
  have hs : (∫ y, (∫ t in a..b, w y t ^ 2) ∂μ) =
      ∫ t in a..b, ∫ y, w y t ^ 2 ∂μ := by
    simp only [intervalIntegral.integral_of_le hab.le]
    exact integral_integral_swap ip
  have he : (∫ t in a..b, ∫ y, w y t ^ 2 ∂μ) ≤ ∫ _t in a..b, E :=
    intervalIntegral.integral_mono_on hab.le it intervalIntegrable_const hE
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [hs] at hi
  exact hi.trans (by nlinarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)])

theorem coherent_doubling_time {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (S Z : A → ℝ) {h E a b : ℝ} (hab : a ≤ b) (hE : 0 < E)
    (iS : Integrable (fun y => S y ^ 3) ν) (iZ : Integrable Z ν)
    (hline : ∀ᵐ y ∂ν, (h ^ 2 / 12) * S y ^ 3 ≤ Z y)
    (haction : (∫ y, Z y ∂ν) ≤ (b - a) ^ 2 * E) :
    Real.sqrt ((h ^ 2 / 12) * (∫ y, S y ^ 3 ∂ν) / E) ≤ b - a := by
  have hi : (h ^ 2 / 12) * (∫ y, S y ^ 3 ∂ν) ≤ ∫ y, Z y ∂ν := by
    simpa only [integral_const_mul] using
      (integral_mono_ae (iS.const_mul (h ^ 2 / 12)) iZ hline)
  calc
    _ ≤ Real.sqrt ((b - a) ^ 2) := Real.sqrt_le_sqrt ((div_le_iff₀ hE).2 (hi.trans haction))
    _ = _ := Real.sqrt_sq (sub_nonneg.mpr hab)

theorem no_accumulation_of_unbounded_budget {τ g : ℕ → ℝ}
    (hleg : ∀ n, g n ≤ τ (n + 1) - τ n)
    (hbudget : ∀ B : ℝ, ∃ N, B < ∑ j ∈ Finset.range N, g j) :
    ¬ ∃ T : ℝ, ∀ n, τ n ≤ T := by
  have hs (N : ℕ) : (∑ j ∈ Finset.range N, g j) ≤ τ N - τ 0 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hleg n]
  rintro ⟨T, hT⟩
  obtain ⟨N, hN⟩ := hbudget (T - τ 0)
  linarith only [hs N, hN, hT N]

end VortexTube
```

The affine-core checks (turns 15–16):

```lean
namespace VortexTube.AffineCore

theorem material_acceleration {x y z ε : ℝ → ℝ} {c t : ℝ}
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t)
    (hx : HasDerivAt x ((-(x t / 2) - c * y t) / ε t) t)
    (hy : HasDerivAt y ((c * x t - y t / 2) / ε t) t)
    (hz : HasDerivAt z (z t / ε t) t) :
    HasDerivAt (fun s => (-(x s / 2) - c * y s) / ε s)
      (-((1 / 4 + c ^ 2) * x t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => (c * x s - y s / 2) / ε s)
      (-((1 / 4 + c ^ 2) * y t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => z s / ε s) (2 * z t / ε t ^ 2) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert (((hx.div_const 2).neg.sub (hy.const_mul c)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply, Pi.neg_apply] <;> field_simp [he.ne'] <;> ring)
  · convert (((hx.const_mul c).sub (hy.div_const 2)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply] <;> field_simp [he.ne'] <;> ring)
  · convert hz.div ht he.ne' using 1 <;> first | rfl | (field_simp [he.ne'] <;> ring)

theorem vertical_tube {ε : ℝ → ℝ} {t : ℝ} (A Z c : ℝ)
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t) :
    (A * ε t) * (2 * c / ε t) = 2 * c * A ∧
    HasDerivAt (fun s => Z / ε s) ((Z / ε t) / ε t) t := by
  constructor
  · field_simp [he.ne']
  · convert (hasDerivAt_const t Z).div ht he.ne' using 1 <;>
      first | rfl | (field_simp [he.ne'] <;> ring)

theorem doubling_budget (A c e H : ℝ) (hA : 0 < A) (hc : 0 < c)
    (he : 0 < e) (hH : 0 < H) :
    let Φ := 2 * c * A
    let Z := e * H
    (2 * c / e = 2 * (2 * c / (2 * e))) ∧
    (Z / e = 2 * (Z / (2 * e))) ∧
    (Φ * (Z / e - Z / (2 * e))) / (Φ * ((Z / e) / e)) = e / 2 := by
  dsimp only
  constructor
  · field_simp [he.ne'] <;> ring
  constructor
  · field_simp [he.ne'] <;> ring
  · field_simp [hA.ne', hc.ne', he.ne', hH.ne'] <;> ring

end VortexTube.AffineCore

namespace VortexTube.CompactCore

theorem rotation_cutoff_peak {χ d u v c : ℝ}
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hd : -1 ≤ d) (hd' : d ≤ 0)
    (huv : u ^ 2 + v ^ 2 = 1) :
    (2 * c * χ * u) ^ 2 + (c * (2 * χ + d) * v) ^ 2 ≤ (2 * c) ^ 2 := by
  have ha : (2 * χ) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 2 - 2 * χ)
      (by linarith : 0 ≤ 2 + 2 * χ)]
  have hb : (2 * χ + d) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 2 - (2 * χ + d))
      (by linarith : 0 ≤ 2 + (2 * χ + d))]
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg (c * u))
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg (c * v))
  linear_combination h₁ + h₂ + 4 * c ^ 2 * huv

theorem affine_speed_sq (x y z c e : ℝ) :
    ((-x / 2 - c * y) / e) ^ 2 + ((c * x - y / 2) / e) ^ 2 + (z / e) ^ 2 =
      ((1 / 4 + c ^ 2) * (x ^ 2 + y ^ 2) + z ^ 2) / e ^ 2 := by
  simp only [div_pow]
  ring

theorem cylinder_stays_in_core {e ε : ℝ} (he : 0 < e) (h : e ≤ ε) :
    e * Real.sqrt e / ε ≤ Real.sqrt ε := by
  apply (div_le_iff₀ (he.trans_le h)).2
  calc
    e * Real.sqrt e ≤ ε * Real.sqrt ε :=
      mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (he.trans_le h).le
    _ = _ := mul_comm _ _

noncomputable def tubeEnergy (c Z ε : ℝ) : ℝ :=
  Z * ((1 / 4 + c ^ 2) / (2 * ε) + Z ^ 2 / (3 * ε ^ 4))

theorem terminal_tube_energy (c : ℝ) {e : ℝ} (he : 0 < e) :
    tubeEnergy c (e * Real.sqrt e) e =
      Real.sqrt e * ((1 / 4 + c ^ 2) / 2 + 1 / 3) := by
  unfold tubeEnergy
  rw [mul_pow, Real.sq_sqrt he.le]
  field_simp [he.ne'] <;> ring

theorem fixed_flux_cap_budget (Φ : ℝ) {e : ℝ} (hΦ : 0 < Φ) (he : 0 < e) :
    let Z := e * Real.sqrt e
    Z / e ^ 2 = 1 / Real.sqrt e ∧
    Φ * (Z / e - Z / (2 * e)) / (Φ * (Z / e ^ 2)) = e / 2 := by
  dsimp only
  constructor
  · have hs := Real.sq_sqrt he.le
    field_simp [he.ne', (Real.sqrt_pos.mpr he).ne'] <;>
      nlinarith only [hs, congrArg (fun x : ℝ => e * x) hs]
  · field_simp [hΦ.ne', he.ne', (Real.sqrt_pos.mpr he).ne'] <;> ring

end VortexTube.CompactCore
```
