REPORT:

**The disjoint shells remove the degree-six obstruction.** For smooth, compactly supported, divergence-free axisymmetric data, the construction gives an exact simultaneous zero of every nonconstant coefficient of \(p(\cdot,0)-Q\) and \(\partial_t p(\cdot,0)-2Q\) throughout the unit ball, for the pressure of the classical local Euler solution. The five-parameter zero is nonsingular. **Neither `Problem.answer_P` nor `Problem.answer_notP` is proved.**

**Construction.** Write \(\rho=|x|\), \(\mu=z/\rho\), \(H_j=\rho^jP_j(\mu)\) with \(P_j\) the Legendre polynomial, and \(D=\rho\partial_\rho\). Use meridional velocities
\[
u_\rho=fP_2,\qquad u_\theta=h\,\partial_\theta P_2,\qquad h=(2f+Df)/6.
\]
Their divergence vanishes because \((\rho^2f)'/\rho^2=6h/\rho\). The core also has \(u_\phi=f\sin\theta\). Take \(f=\rho\) up to radius 1, zero from radius 2, and on the collar take
\[
f=\rho^{-13}(2-\rho)^4(1+18y+157y^2+888y^3),\qquad y=\rho-1.
\]
Thus on the unit ball \(u=Lx=(-x_1/2-x_2,x_1-x_2/2,x_3)\).

For the three meridional shells, use dilates \(b_i U(x/R_i)\), \(R_i=3,9,27\), of one swirl-free prototype with
\[
f=(D+1)(D-8)(D-12)
  \big[\rho^{13}(\rho-1)^6(2-\rho)^6\mathbf1_{[1,2]}\big].
\]
Finally put a pure toroidal shell outside all three, with
\[
u_\phi=\sin\theta\,\psi(\rho/64)(d+e\mu^2),\qquad
\psi(s)=s^4(s-1)^4(2-s)^4\mathbf1_{[1,2]}.
\]
Before choosing the five amplitudes, smooth the prototypes by averaging dilations against a nonnegative \(C^\infty_c\) density of mass one on \(1<\lambda<1+2^{-512}\). Use \(U(x/\lambda)\) for the shells and \(\lambda U(x/\lambda)\) for the core. This is smoothing in log radius; it preserves divergence, disjoint supports, angular modes, and the *exact* affine field on the unit ball.

**All residual coefficients.** Put \(J_j=\int_0^\infty \rho^{-j-1}\psi(\rho/64)^2\,d\rho>0\), now using the smoothed profile. Modulo a constant, the initial pressure residual is \(A_2H_2+A_4H_4\), where
\[
 A_2=\frac{123}{140}-\frac{16}{105}J_2e(3d+e),\qquad
 A_4=Y-\frac{16}{231}J_4e^2,\qquad
 Y=c_4+m_4\sum_i b_i^2R_i^{-4}.
\]
Indeed, writing \(f_{\rm core}=\rho\chi\), the isolated core contributes
\[
 c_2=\frac{107}{140}-\frac4{35}\int_1^\infty(\chi^2)'=\frac{123}{140},
 \qquad c_4=\frac4{21}\int_1^\infty\frac{\chi'^2}{\rho}>0.
\]
The shell's meridional degree-two integrand is a total derivative with zero boundary values, while \(m_4=(12/7)\int(f-2h)^2\rho^{-5}\,d\rho\ge0\). In particular \(Y>0\) for *all* meridional amplitudes.

On \(A_2=A_4=0\), the entire nonconstant first pressure-derivative residual is
\[
 \sum_{j=2,4,6}T_jH_j,\qquad
 T_j=t_j+s_j\sum_i b_i^3R_i^{-j-1}.
\]
Here \(t_j\) is the core contribution minus the target, computed with calibrated pressure Cauchy data at \(\rho=1\); \(s_j\) is the unit meridional shell's self contribution. Three facts justify this formula:

1. The computation uses the full acceleration \(w=-(u\cdot\nabla)u-\nabla p\). On a meridional shell, the other supports contribute only homogeneous pressure modes \(\rho^\alpha P_k\), \(k=2,4\), \(\alpha=k,-k-1\), up to constants. The potentially nonzero contributions of their gradients to the rate rows are exactly
   \[
   \begin{array}{c|c|c}
   j &(k,\alpha)&\text{contribution per unit coefficient}\\ \hline
   2&(4,4)&-4M_0/5\\
   2&(4,-5)&40M_{-9}\\
   4&(2,-3)&-40M_{-9}\\
   6&(4,-5)&-1680M_{-13}/13
   \end{array}
   \qquad M_a=\int \rho^a f(\rho)\,d\rho.
   \]
   All three moments vanish: integration by parts replaces \(D+c\) by \(c-a-1\). Dilation multiplies \(M_a\) by \(\lambda^{a+1}\), so smoothing preserves the zeros exactly.
2. On the outer toroidal support, \(w\) is meridional. Consequently \(u\otimes w+w\otimes u\) has only mixed azimuthal entries and pairs to zero with every axisymmetric harmonic Hessian. The outer shell may have a degree-six **exterior** initial pressure; its degree-six **interior** coefficient is zero. Its placement outside every meridional support matters.
3. On the calibrated core, \(w=Lx\) in the unit ball. On the collar and meridional shells, the poloidal acceleration has degrees at most four, giving rate source degrees at most six. Reflection excludes odd degrees; the degree-zero harmonic is constant. Dilation of a shell multiplies its self rate coefficient by \(R_i^{-j-1}\): acceleration supplies one inverse length in addition to the degree-\(j\) pressure scaling.

The off-calibration calculation also identifies what would be missed by treating the pressure-rate residual as harmonic before setting \(A_2=A_4=0\). Its additional terms, modulo constants, are
\[
 A_2\left(\rho^2+\frac27H_2\right)
 +A_4\left(\frac{18}{7}\rho^2H_2-\frac{2(2I+1)}5H_2+\frac{60}{77}H_4\right),
 \qquad I=\int_1^\infty f_{\rm core}(\rho)\,d\rho .
\]
They come from the change \(-\nabla(A_2H_2+A_4H_4)\) in the core and collar acceleration. Thus they all vanish at the proposed zero.

**Exact moment certificate.** Two rational computations agreed: pairing \(u\otimes w+w\otimes u\) with the irregular harmonic Hessians, and independently solving
\[
 -\Delta p=\operatorname{tr}((\nabla u)^2),\qquad
 -\Delta p_t=2\operatorname{tr}(\nabla u\,\nabla w).
\]
In the latter computation, a collar source \(c\rho^nP_j\) has particular pressure
\(-c\rho^{n+2}P_j/((n+2)(n+3)-j(j+1))\). Match to the regular interior and decaying exterior for the isolated actuator, or to \(Q,\partial_\rho Q\) at radius 1 for the calibrated core. Project the resulting rate source onto \(P_j\) and integrate its radial coefficient with weight \(\rho^{1-j}/(2j+1)\). This gave the following values **before** smoothing:

| \(j\) | Core residual \(t_j\) | Meridional self rate \(s_j\) |
|---|---:|---:|
| 2 | \(163510543032379189121221729847/171386999270697789875552256000\) | \(38309805613740350696704908404977476/17194402941011477413461229\) |
| 4 | \(-11267931727777876204037977033/12633670231954294225112137728\) | \(-424436736824881920361298451473837568/3529696096693553285932357925\) |
| 6 | \(-40451972925718311719007596611/57506202036206521332793344000\) | \(-187463547481252007848147866980808192/262205995754378244097832303\) |

The smoothing bounds were \(|\delta s_j|\le 2^{-311}\) and \(|\delta t_j|\le 2^{-370}\). For the first bound, the irregular harmonic Hessian norms are at most \(H=13531/2\) on \(\rho\ge1\). With the coefficient bound \(B\) from turn 13 and \(\eta=2^{-512}\), the velocity and gradient differences are bounded by \(B\eta\). In measure \(dx/(4\pi)\) the support has volume at most 9; \(L^2\) contraction of the Leray projection gives \(\|\delta w\|_2\le6B^2\eta\), hence a rate error at most \(54HB^3\eta\). For the core, turn 16 includes the change in *both* calibrating harmonic gradients; the calibrated stresses agree inside the unit ball, so no singular Hessian estimate at the origin is used.

For the **smoothed** moments set \(V_{ji}=R_i^{-j-1}\). Its determinant is exactly \(-5120/16677181699666569\), and all three \(s_j\) are nonzero. The exact solution is
\[
 (b_i^3)_i=-V^{-1}(t_j/s_j)_j,\qquad
 e=\sqrt{\frac{231Y}{16J_4}},\qquad
 d=\frac{105(123/140)/(16J_2e)-e}{3}.
\]
These definitions, not rounded amplitudes, set all five rows to zero. Rational enclosures for the resulting parameters are
\[
\begin{aligned}
10^9 b_1&\in(-13001146,-13001145),&
10^9 b_2&\in(46517990,46517991),&
10^9 b_3&\in(-103981044,-103981043),\\
10^6d&\in(-1809573688318,-1809573688317),&
10^6e&\in(5428839422965,5428839422966).
\end{aligned}
\]
With variables ordered \((d,e,b_1,b_2,b_3)\) and harmonic rows ordered \((A_2,A_4,[H_2]p_t,[H_4]p_t,[H_6]p_t)\), the Jacobian determinant lies in \(10^{-9}(-98383541,-98383540)\). Indeed, subtracting multiples of the first two rows removes the off-calibration terms, leaving determinant
\[
 \frac{48\cdot32}{105\cdot231}J_2J_4e^2\;
 27(b_1b_2b_3)^2\,s_2s_4s_6\det V .
\]

**What this establishes for Euler.** On the unit ball the classical local solution has \(u=Lx,\ u_t=Lx,\ u_{tt}=2Lx\) at launch: the last identity follows by differentiating Euler once and using \(\nabla p_t=2\nabla Q\). This matches the collapsing affine solution through the second velocity derivative. It gives no bound on the pressure defect at positive times, much less up to the affine collapse time. The shell family therefore succeeds for the requested initial matching problem, not for proving collapse or global continuation.

**Lean status.** The following proof texts compiled separately in turns 9, 10 and 15. They verify the scalar calibration, moment annihilation, and radial Green identity; the three-dimensional reduction and numerical certificates above were not formalized in Lean. Turn 19's extra `ShellCore.initial_pressure_rows` did **not** compile: two `rw` calls did not reduce a lambda application before rewriting `f r`. Its proposed lower bound follows analytically from \(1=(\int_1^b\chi')^2\le(\int_1^b\chi'^2/\rho)(b^2-1)/2\), but is not counted as a compiled lemma.

```lean
namespace ShellJets

private theorem real_cube (a : ℝ) : ∃ b : ℝ, b ^ 3 = a := by
  have pos (v : ℝ) (hv : 0 < v) : Real.exp (Real.log v / 3) ^ 3 = v := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hv using 1 <;> congr 1 <;> push_cast <;> ring
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨-Real.exp (Real.log (-a) / 3), ?_⟩
    linear_combination -(pos (-a) (neg_pos.mpr h))
  · exact ⟨0, by simp [h]⟩
  · exact ⟨_, pos a h⟩

private theorem dilation_moments (A B C : ℝ) :
    ∃ x y z : ℝ,
      x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3 = A ∧
      x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5 = B ∧
      x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7 = C := by
  let w := fun i j k : ℝ => (C - (j+k)*B + j*k*A) / ((i-j)*(i-k))
  obtain ⟨x, hx⟩ := real_cube (3^3 * w (1/9) (1/81) (1/729))
  obtain ⟨y, hy⟩ := real_cube (9^3 * w (1/81) (1/9) (1/729))
  obtain ⟨z, hz⟩ := real_cube (27^3 * w (1/729) (1/9) (1/81))
  refine ⟨x, y, z, ?_, ?_, ?_⟩ <;>
    rw [hx, hy, hz] <;> norm_num [w] <;> ring

theorem simultaneous_calibration
    (c₂ t₂ t₄ t₆ s₂ s₄ s₆ J₂ J₄ : ℝ) (c₄ : ℝ → ℝ → ℝ → ℝ)
    (hs₂ : s₂ ≠ 0) (hs₄ : s₄ ≠ 0) (hs₆ : s₆ ≠ 0)
    (hJ₂ : 0 < J₂) (hJ₄ : 0 < J₄) (hc₄ : ∀ x y z, 0 < c₄ x y z) :
    ∃ x y z d e : ℝ,
      c₂ - 16/105 * J₂ * e * (3*d + e) = 0 ∧
      c₄ x y z - 16/231 * J₄ * e^2 = 0 ∧
      t₂ + s₂ * (x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3) = 0 ∧
      t₄ + s₄ * (x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5) = 0 ∧
      t₆ + s₆ * (x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7) = 0 := by
  obtain ⟨x, y, z, hx, hy, hz⟩ :=
    dilation_moments (-t₂/s₂) (-t₄/s₄) (-t₆/s₆)
  let e := Real.sqrt (231 * c₄ x y z / (16*J₄))
  have hp : 0 < 231 * c₄ x y z / (16*J₄) :=
    div_pos (mul_pos (by norm_num) (hc₄ x y z)) (mul_pos (by norm_num) hJ₄)
  have he : 0 < e := Real.sqrt_pos.mpr hp
  have he₂ : e^2 = 231 * c₄ x y z / (16*J₄) := Real.sq_sqrt hp.le
  refine ⟨x, y, z, (105*c₂/(16*J₂*e) - e)/3, e, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hJ₂.ne', he.ne'] <;> ring
  · rw [he₂]
    field_simp [hJ₄.ne'] <;> ring
  · rw [hx]
    field_simp [hs₂] <;> ring
  · rw [hy]
    field_simp [hs₄] <;> ring
  · rw [hz]
    field_simp [hs₆] <;> ring

end ShellJets

namespace ShellMellin

noncomputable def op (c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv f r + c * f r

def CollarRegular (f : ℝ → ℝ) : Prop :=
  (∀ r ∈ uIcc (1 : ℝ) 2, DifferentiableAt ℝ f r) ∧
  ContinuousOn (deriv f) (uIcc (1 : ℝ) 2) ∧ f 1 = 0 ∧ f 2 = 0

theorem moment_step {f : ℝ → ℝ} (hf : CollarRegular f) (c : ℝ) (n : ℕ) :
    (∫ r in (1 : ℝ)..2, op c f r / r ^ n) =
      (c + (n : ℝ) - 1) * (∫ r in (1 : ℝ)..2, f r / r ^ n) := by
  obtain ⟨hd, cd, h₁, h₂⟩ := hf
  have hn (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) : r ≠ 0 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
    exact (lt_of_lt_of_le zero_lt_one hr.1).ne'
  have cf : ContinuousOn f (uIcc (1 : ℝ) 2) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have co : ContinuousOn (op c f) (uIcc (1 : ℝ) 2) :=
    (continuousOn_id.mul cd).add (continuousOn_const.mul cf)
  have cq : ContinuousOn (fun r => f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    cf.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have ca : ContinuousOn (fun r => op c f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    co.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have cb : ContinuousOn (fun r => (c + (n : ℝ) - 1) * (f r / r ^ n))
      (uIcc (1 : ℝ) 2) := continuousOn_const.mul cq
  have dF (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) :
      HasDerivAt (fun x => x * f x / x ^ n)
        (op c f r / r ^ n - (c + (n : ℝ) - 1) * (f r / r ^ n)) r := by
    have H := ((hasDerivAt_id r).mul (hd r hr).hasDerivAt).div
      ((hasDerivAt_id r).pow n) (show (id r) ^ n ≠ 0 from pow_ne_zero n (hn r hr))
    convert H using 1 <;> first | rfl |
      (dsimp [op]; cases n <;> simp [pow_succ] <;> field_simp [hn r hr] <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dF
    (ca.intervalIntegrable.sub cb.intervalIntegrable)
  rw [intervalIntegral.integral_sub ca.intervalIntegrable cb.intervalIntegrable,
    intervalIntegral.integral_const_mul] at he
  simpa [h₁, h₂, sub_eq_zero] using he

theorem remote_moments_zero {f : ℝ → ℝ}
    (h₀ : CollarRegular f) (h₁ : CollarRegular (op (-12) f))
    (h₂ : CollarRegular (op (-8) (op (-12) f))) :
    ∀ n ∈ ({0, 9, 13} : Finset ℕ),
      (∫ r in (1 : ℝ)..2, op 1 (op (-8) (op (-12) f)) r / r ^ n) = 0 := by
  intro n hn
  rw [moment_step h₂ 1 n, moment_step h₁ (-8) n, moment_step h₀ (-12) n]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h <;> subst n <;> norm_num

end ShellMellin

namespace ShellGreen

theorem full_pressure_mode {a b t j : ℝ} {p v F : ℝ → ℝ}
    (ht : t ∈ Icc a b) (cF : ContinuousOn F (Icc a b))
    (dp : ∀ s ∈ Icc a b, HasDerivAt p (v s) s)
    (dv : ∀ s ∈ Icc a b, HasDerivAt v
      (j * (j + 1) * p s - v s - F s) s)
    (regular_inside : v a = j * p a)
    (decaying_outside : v b = -(j + 1) * p b) :
    (2*j + 1) * p t =
      (∫ s in a..t, Real.exp ((j+1)*s) * F s) / Real.exp ((j+1)*t) +
      (∫ s in t..b, Real.exp (-j*s) * F s) / Real.exp (-j*t) := by
  have de (k s : ℝ) :
      HasDerivAt (fun x : ℝ => Real.exp (k*x)) (Real.exp (k*s)*k) s := by
    have dk : HasDerivAt (fun x : ℝ => k*x) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    simpa [mul_comm] using dk.exp
  have left : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have right : uIcc t b ⊆ Icc a b := by
    rw [uIcc_of_le ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  have ci (k : ℝ) : Continuous (fun x : ℝ => Real.exp (k*x)) := by fun_prop
  have dL (s : ℝ) (hs : s ∈ uIcc a t) :
      HasDerivAt (fun x => Real.exp ((j+1)*x) * (j*p x - v x))
        (Real.exp ((j+1)*s) * F s) s := by
    convert (de (j+1) s).mul (((dp s (left hs)).const_mul j).sub (dv s (left hs)))
      using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have dR (s : ℝ) (hs : s ∈ uIcc t b) :
      HasDerivAt (fun x => Real.exp (-j*x) * (-(v x + (j+1)*p x)))
        (Real.exp (-j*s) * F s) s := by
    convert (de (-j) s).mul
      (((dv s (right hs)).add ((dp s (right hs)).const_mul (j+1))).neg)
      using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.add_apply]; ring)
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt dL
    (((ci (j+1)).continuousOn.mul (cF.mono left)).intervalIntegrable)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR
    (((ci (-j)).continuousOn.mul (cF.mono right)).intervalIntegrable)
  rw [hL, hR, regular_inside, decaying_outside]
  field_simp [(Real.exp_pos ((j+1)*t)).ne', (Real.exp_pos (-j*t)).ne'] <;> ring

end ShellGreen
```
