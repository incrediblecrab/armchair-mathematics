REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The winding argument gives the pressure-independent estimate
\[
\boxed{\displaystyle \pi\int_G gD_g(t)^2\,dg\ \le\ KEt.}
\]
It does **not** give a sign for the generated axial strain. Two upper arcs with the same equatorial endpoints have the same initial differential winding rate \(7g/36>0\), yet their generated strain rates have opposite signs. The obstruction is where the winding occurs along the arc, not whether either endpoint reverses radial direction.

**Winding and energy.** Consider a regular material band of a smooth axisymmetric flow, away from \(r=0\), with \(\Gamma=ru^\theta=g>0\). Choose \(q\) initially so that \(X_q=\omega\), and let \(\alpha\) rotate the chart about the axis. The identity \(X_q=\omega(t,X)\) persists: both sides solve the linear equation \(\partial_t Y=(\nabla v)(X,t)Y\) with the same initial value. In cylindrical coordinates this gives
\[
r_q=-\Gamma_z/r,\qquad z_q=\Gamma_r/r,\qquad \theta_q=\omega^\theta/r.
\]
Since \(\Gamma(t,X)=g\), differentiation in \(g\) gives \(\Gamma_r r_g+\Gamma_z z_g=1\). Consequently \(r(r_gz_q-r_qz_g)=1\), and the volume element of the injective chart is \(dg\,d\alpha\,dq\).

The lifted angle displacement at a fixed material label satisfies
\[
F=\theta(t)-\theta(0)=\int_0^t \frac{g}{r(s)^2}\,ds,\qquad
F_q=\eta_t-\eta_0,\qquad \eta_s=(\omega^\theta/r)(s,X(s)).
\]
In particular \(F\ge0\). The equatorial particle radii remain ordered by uniqueness of the equatorial flow. Hence \(D_g=F_{\rm in}-F_{\rm out}\ge0\): its derivative is \(g(r_{\rm in}^{-2}-r_{\rm out}^{-2})>0\). For any uniform bound \(K\ge |F_q|\) on the band,
\[
D_g^2\le F_{\rm in}^2-F_{\rm out}^2
       \le \int_{\rm arc}2F|F_q|\,dq
       \le 2K\int_{\rm arc}F\,dq .
\]
On the transported upper band \(B(s)\), the Jacobian and Fubini give
\[
2\pi\int_G\!\int_{\rm arc}gF\,dq\,dg
=\int_0^t\int_{B(s)}(u^\theta)^2\,dx\,ds\le Et,
\]
because \(g(g/r^2)=(g/r)^2\). Multiplying the arc inequality by \(\pi g\) and integrating proves the displayed budget. It does not bound \(K\) from above.

**Signed strain test.** For a reflected band, the Biot–Savart contribution to \(\partial_z u_z(0,t)\) is \(\int W_t\eta_t\,dq\,dg\), where \(W=3r^2z/(r^2+z^2)^{5/2}\). Indeed, differentiating the axial velocity kernel gives \(3r z\,\omega^\theta/[4\pi(r^2+z^2)^{5/2}]\) against volume; angular integration and reflection give the stated weight. At each \(g\) the *generated* contribution is therefore
\[
S_g(t)=\int W_t F_q\,dq=-\int F\,\partial_qW_t\,dq.
\]
There is no boundary term because both endpoints have \(z=0\). This is not generally the change in total strain: the initially present \(\eta_0\) is also weighted by the changing \(W_t\).

At \(t=0\), \(F_q=0\), so differentiating \(W_t\) contributes nothing to \(S'_g(0)\). Orient the upper arc from inner to outer. Then
\[
S'_g(0)=\int W\,d(g/r^2)=-g\int_{\rm arc} L_z(r)\,dr,\qquad
L_h(r)=\frac{6h}{r(r^2+h^2)^{5/2}}.
\]
Vertical portions contribute zero. The following two arcs both start at \((3/2,0)\), end at \((2,0)\), and hence have \(D'_g(0)=g(4/9-1/4)=7g/36\).

| Upper arc, specified by its intermediate vertices | Generated rate |
|---|---|
| \((3/2,2),(2,2)\) | \(S'_g(0)/g=-\int_{3/2}^2 L_2(r)\,dr\le-1/128\) |
| \((3/2,2),(1,2),(1,4),(2,4)\) | \(S'_g(0)/g=\int_1^{3/2}L_2(r)\,dr-\int_1^2L_4(r)\,dr\ge1/128\) |

The margins use only \(L_2\ge1/16\) on \([1,3/2]\), \(L_4\le3/128\) on \([1,2]\), and \(L_2\ge1/64\) on \([3/2,2]\). In the second arc the inward horizontal segment carries more weight than the longer outward segment.

These strict signs survive smooth rounding: each corner replacement has length \(O(\varepsilon)\), and \(L_z(r)\) is bounded on a compact neighborhood of the arcs. The endpoints and their vertical segments need not change. Analytically, the rounded arcs can be realized as regular initial swirl levels: reflect each across the equator, choose \(\Gamma=g\) on the resulting smooth closed curve, increase it in the inward normal direction in a thin collar, and flatten it to constants inside and to zero outside. Then \(u_0=(\Gamma/r)e_\theta\) is smooth, compactly supported away from the axis, and divergence-free. Its initial \(\eta_0\) is zero. Continuity gives the same strict sign on a sufficiently narrow band of nearby levels and, on the local smooth evolution, the corresponding sign of generated strain for sufficiently small positive time. This realization is an analytic argument, not a Lean theorem about `EulerGlobalSol`.

**What failed.** Endpoint winding alone cannot determine even the initial sign of the weighted contribution. No estimate here forces its persistence, controls \(K\), or controls the rest of the flow. Thus the energy estimate is useful as a necessary condition, but the proposed inference from differential winding to sustained axial strain is ruled out without an additional geometric hypothesis.

**Lean record.** Turn 3 compiled successfully. The independent winding-budget and signed-test declarations below also elaborated without errors in turn 7. That submission as a whole did **not** compile: its separate `accumulated_swirl_energy` proof failed when `rw [div_pow]` did not match beneath an unreduced lambda application. I do not count that Fubini lemma, the Euler chart construction, or either answer theorem as Lean-verified. Here is the Lean text of the successful declarations, with the failed declaration omitted:

```lean
namespace SwirlWinding

theorem endpoint_winding_cost {F dF : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (horder : F b ≤ F a)
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (dF q) q)
    (hd : ContinuousOn dF (uIcc a b))
    (hpos : ∀ q ∈ Icc a b, 0 ≤ F q)
    (hK : ∀ q ∈ Icc a b, |dF q| ≤ K) :
    (F a - F b) ^ 2 ≤ 2 * K * ∫ q in a..b, F q := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have hD (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => -(F s ^ 2)) (2 * F q * (-dF q)) q := by
    convert ((hF q hq).pow 2).neg using 1 <;> simp <;> ring
  have cg : ContinuousOn (fun q => 2 * F q * (-dF q)) (uIcc a b) :=
    (continuousOn_const.mul cF).mul hd.neg
  have cu : ContinuousOn (fun q => (2 * K) * F q) (uIcc a b) :=
    continuousOn_const.mul cF
  have hi : (∫ q in a..b, 2 * F q * (-dF q)) ≤ ∫ q in a..b, (2 * K) * F q :=
    intervalIntegral.integral_mono_on hab cg.intervalIntegrable cu.intervalIntegrable
      (fun q hq => calc
        2 * F q * (-dF q) ≤ (2 * F q) * K :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hK q hq))
            (mul_nonneg (by norm_num) (hpos q hq))
        _ = (2 * K) * F q := by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD cg.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hi
  have hp := mul_nonneg (hpos b ⟨hab, le_rfl⟩) (sub_nonneg.mpr horder)
  nlinarith only [hi, hp]

theorem band_winding_cost {G : Set ℝ} {D A : ℝ → ℝ} {K E t : ℝ}
    (hG : MeasurableSet G) (hg : ∀ g ∈ G, 0 ≤ g) (hK : 0 ≤ K)
    (hD : IntegrableOn (fun g => g * D g ^ 2) G)
    (hA : IntegrableOn (fun g => g * A g) G)
    (hleg : ∀ g ∈ G, D g ^ 2 ≤ 2 * K * A g)
    (henergy : 2 * Real.pi * (∫ g in G, g * A g) ≤ E * t) :
    Real.pi * (∫ g in G, g * D g ^ 2) ≤ K * (E * t) := by
  have hAi : Integrable (fun g => g * A g) (volume.restrict G) := hA
  have hi : (∫ g in G, g * D g ^ 2) ≤ ∫ g in G, (2 * K) * (g * A g) := by
    apply integral_mono_ae hD (hAi.const_mul _)
    filter_upwards [ae_restrict_mem hG] with g hmem
    calc
      g * D g ^ 2 ≤ g * (2 * K * A g) :=
        mul_le_mul_of_nonneg_left (hleg g hmem) (hg g hmem)
      _ = (2 * K) * (g * A g) := by ring
  rw [integral_const_mul] at hi
  calc
    _ ≤ Real.pi * ((2 * K) * ∫ g in G, g * A g) :=
      mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    _ = K * (2 * Real.pi * ∫ g in G, g * A g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hK

theorem generated_strain_pairing {F W dW η₀ η₁ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (η₁ q - η₀ q) q)
    (hW : ∀ q ∈ uIcc a b, HasDerivAt W (dW q) q)
    (cη : ContinuousOn (fun q => η₁ q - η₀ q) (uIcc a b))
    (cdW : ContinuousOn dW (uIcc a b)) (ha : W a = 0) (hb : W b = 0) :
    (∫ q in a..b, W q * (η₁ q - η₀ q)) = -(∫ q in a..b, F q * dW q) := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun q hq => (hW q hq).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (fun q => W q * (η₁ q - η₀ q)) (uIcc a b) := cW.mul cη
  have c₂ : ContinuousOn (fun q => F q * dW q) (uIcc a b) := cF.mul cdW
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => F s * W s)
        (W q * (η₁ q - η₀ q) + F q * dW q) q := by
    convert (hF q hq).mul (hW q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    (c₁.add c₂).intervalIntegrable
  rw [intervalIntegral.integral_add c₁.intervalIntegrable c₂.intervalIntegrable,
    ha, hb, mul_zero, mul_zero, sub_zero] at he
  linarith only [he]

theorem chart_jacobian {r Γr Γz rg zg rq zq : ℝ}
    (hr : r ≠ 0) (hg : Γr * rg + Γz * zg = 1)
    (hq₁ : rq = -Γz / r) (hq₂ : zq = Γr / r) :
    r * (rg * zq - rq * zg) = 1 := by
  rw [hq₁, hq₂, ← hg]
  field_simp [hr] <;> ring

theorem lifted_angle_derivative {r θ : ℝ → ℝ} {q ωx ωy : ℝ}
    (hr : DifferentiableAt ℝ r q) (hθ : DifferentiableAt ℝ θ q)
    (hp : r q ≠ 0)
    (hx : HasDerivAt (fun s => r s * Real.cos (θ s)) ωx q)
    (hy : HasDerivAt (fun s => r s * Real.sin (θ s)) ωy q) :
    HasDerivAt θ ((Real.cos (θ q) * ωy - Real.sin (θ q) * ωx) / r q) q := by
  have hx' := hx.unique (hr.hasDerivAt.mul ((Real.hasDerivAt_cos (θ q)).comp q hθ.hasDerivAt))
  have hy' := hy.unique (hr.hasDerivAt.mul ((Real.hasDerivAt_sin (θ q)).comp q hθ.hasDerivAt))
  have he : (Real.cos (θ q) * ωy - Real.sin (θ q) * ωx) / r q = deriv θ q := by
    apply (div_eq_iff hp).2
    rw [hx', hy']
    calc
      _ = (deriv θ q * r q) * (Real.sin (θ q) ^ 2 + Real.cos (θ q) ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [he]
  exact hθ.hasDerivAt

noncomputable def horizontalDensity (h r : ℝ) : ℝ :=
  6 * h / (r * Real.sqrt (r ^ 2 + h ^ 2) ^ 5)

theorem weighted_initial_winding_rate {r : ℝ → ℝ} {q dr g z : ℝ}
    (hr : HasDerivAt r dr q) (hp : 0 < r q) :
    (3 * r q ^ 2 * z / Real.sqrt (r q ^ 2 + z ^ 2) ^ 5) *
      deriv (fun s => g / r s ^ 2) q = -g * horizontalDensity z (r q) * dr := by
  have he : (fun s => g / r s ^ 2) = ((fun _ : ℝ => g) / r ^ 2) := by
    funext s
    simp only [Pi.div_apply, Pi.pow_apply]
  have hd := (hasDerivAt_const q g).div (hr.pow 2) (pow_ne_zero 2 hp.ne')
  have hs : 0 < Real.sqrt (r q ^ 2 + z ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [he, hd.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
  unfold horizontalDensity
  field_simp [hp.ne', hs.ne'] <;> ring

private theorem density_cont {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    ContinuousOn (horizontalDensity h) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro r hr
  have hr' : 0 < r := ha.trans_le hr.1
  unfold horizontalDensity
  fun_prop (disch := positivity)

private theorem density_lower {r h R M c : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hR : r ≤ R) (hM : 0 ≤ M)
    (hs : r ^ 2 + h ^ 2 ≤ M ^ 2) (hc : 0 ≤ c)
    (hb : c * (R * M ^ 5) ≤ 6 * h) : c ≤ horizontalDensity h r := by
  have hs' : Real.sqrt (r ^ 2 + h ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hM)
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 5
  have hd := mul_le_mul hR hp (by positivity) (hr.le.trans hR)
  unfold horizontalDensity
  exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left hd hc).trans hb)

theorem overhang_strain_test :
    (1 / 128 : ℝ) ≤
      (∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r) -
        (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ∧
    -(∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r) ≤ -(1 / 128 : ℝ) := by
  have lo (r : ℝ) (hr : r ∈ Icc 1 (3 / 2 : ℝ)) :
      (1 / 16 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 3 / 2) (M := 5 / 2)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have hi (r : ℝ) (hr : r ∈ Icc 1 (2 : ℝ)) :
      horizontalDensity 4 r ≤ 3 / 128 := by
    have hr' : 0 < r := by linarith only [hr.1]
    have hs : (4 : ℝ) ≤ Real.sqrt (r ^ 2 + (4 : ℝ) ^ 2) := calc
      _ = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r])
    have hd := mul_le_mul hr.1 (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hs 5)
      (by norm_num) hr'.le
    unfold horizontalDensity
    apply (div_le_iff₀ (by positivity)).2
    calc
      (6 : ℝ) * 4 = (3 / 128) * (1 * 4 ^ 5) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have mid (r : ℝ) (hr : r ∈ Icc (3 / 2 : ℝ) 2) :
      (1 / 64 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 2) (M := 3)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have h₁ : (∫ _r in (1 : ℝ)..(3 / 2), (1 / 16 : ℝ)) ≤
      ∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable lo
  have h₂ : (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ≤
      ∫ _r in (1 : ℝ)..2, (3 / 128 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable
      intervalIntegrable_const hi
  have h₃ : (∫ _r in (3 / 2 : ℝ)..2, (1 / 64 : ℝ)) ≤
      ∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable mid
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃]

end SwirlWinding
```
