REPORT:

Neither `answer_P` nor `answer_notP` is proved. The signed stretch-loss identity and its exact doubling threshold compiled in Lean. For the calibrated datum, the full-space numerical enclosure did **not** reach \(T=3/5\). Its best fixed-\(T\) prefix bound was \(0.497936029\) through \(s=0.0000115\); the next step gave an upper bound of \(0.512194511\). The dominant charges were the toroidal collar and the occupied inner collars, not the infinite exterior. This is a failure of the upper bound, not evidence against doubling.

**What the time steps establish.** Write
\[
I_T(b)=\int_0^b K(T,s)J(s)\left(p_{zz}(0,s)+\frac{2}{(1-s)^2}\right)\,ds.
\]
The following are analytic/computational bounds for the classical strong branch, using the smoothed calibration and its coefficient enclosures from the research log. They are **not** Lean theorems about `EulerGlobalSol`.

| Quantity | Result |
|---|---:|
| Strong existence interval controlled by the norm boxes in turn 14 | \(\displaystyle \left[0,\frac{16739777}{327680000000}\right]\) |
| Last fixed-\(T\) prefix below the margin, turn 19 | \(\displaystyle I_{3/5}\!\left(\frac{23}{2000000}\right)\le\frac{497936029}{10^9}\) |
| Next fixed-\(T\) prefix upper bound | \(\displaystyle I_{3/5}\!\left(\frac{29}{2500000}\right)\le\frac{512194511}{10^9}\) |
| Separate moving-endpoint bound, turn 14 | \(\displaystyle I_b(b)\le\frac{62367683}{125000000}\quad\text{at }b=\frac{261559}{5120000000}\) |

The two integrals in the last three rows must not be interchanged: \(I_b(b)=(1-b)^{-1}-J(b)\), whereas \(I_{3/5}(b)\) charges the short prefix with the kernel for the requested final time. It does not require assuming that the solution already exists through \(3/5\).

At the first fixed-\(T\) step over budget, the individual upper charges, separately rounded upward to multiples of \(10^{-6}\), were:

| Advected launch source | Affine ball, new source | Occupied inner collars | Vacuum gaps | Toroidal collar | Exterior | Reference change |
|---:|---:|---:|---:|---:|---:|---:|
| 0.003655 | 0.006607 | 0.230535 | 0.020527 | 0.236233 | 0.014641 | 0.000001 |

**How the enclosure was obtained.** For \(A=\nabla u\), \(q=\operatorname{tr}(A^2)\), write \(\nabla^2p=-qI/3+\mathcal Tq\), where \(\mathcal T\) is the traceless principal-value Newton Hessian on all of \(\mathbb R^3\). Then
\[
D_t A=-\operatorname{dev}(A^2)-\mathcal Tq,\qquad
D_t q=2\operatorname{tr}(A\,D_t A).
\]
The launch computation enclosed the radial profiles and their log-radius derivatives by Bernstein subdivision, including the preceding cell under dilation and the affine or zero extension at each edge. It gave \(\|A_0\|_\infty\le2758\), \(\|q_0\|_\infty\le1346243\), and \(\|\operatorname{dev}(A_0^2)\|_\infty\le694109\), using Frobenius matrix norms.

The global steps tracked supremum, \(1/2\)-Hölder, and \(L^2\) bounds. The Newton estimate subtracts the source value in a near ball, integrates the bounded source over a middle annulus, and uses Cauchy–Schwarz on the unbounded tail. Material products are bounded using the two displayed evolution equations; the Hölder transport cost is at most \(\|\operatorname{sym} A\|_{\rm op}/2\) times the seminorm. With \(x\) the left-end norm bounds, \(y\) a trial box, and \(R(y)\) the rate bounds throughout that box, the rational step was accepted only if \(x+\Delta t\,R(y)<y\) componentwise after outward rounding. This prevents a first exit on the step. The finite gradient roof permits continuation by the classical \(H^s\) energy estimate. This argument concerns the strong branch with Newtonian pressure; it makes no comparison claim for other solutions in the formal class.

For the sharper origin estimate, turn 19 split the source in material labels into the transported launch value and the increment. It enclosed \(|A(X(a,t),t)-A_0(a)|\) separately in the six radial bands with endpoints \(0,9/4,15/2,23,59,144,\infty\). In vacuum the transported vorticity stays zero, so \(A\) is symmetric and \(q=|A|^2\ge0\). There one can use the angular mean of the positive or negative part of \(3\cos^2\theta-1\), namely \(2/(3\sqrt3)\), instead of the absolute mean. On the toroidal labels \(A_0\) is off-block in the meridional–azimuthal decomposition while the axisymmetric pressure Hessian is block diagonal. Thus \(D_tq=0\) there at launch; the enclosure charges the subsequently generated diagonal blocks rather than assuming this cancellation persists. The exterior beyond the radial split was bounded by the full material \(L^2\) increment. Finally \(K(3/5,s)\) is nonnegative and decreasing in \(s\), allowing each step’s upper charge to use its left-end kernel value. The computation retains the vacuum sign, but still loses cancellations in the two large occupied-collar terms.

**Full-space fourth-order check.** The matched jets give \(p_{zz}(0,0)=-2\) and \(\partial_t p_{zz}(0,0)=-4\). Differentiating \(J''=-p_{zz}J\) twice gives \(J^{(4)}(0)=12-\partial_t^2p_{zz}(0,0)\). Hence the coefficient of \(t^4\) in the loss is \((12+\partial_t^2p_{zz}(0,0))/24\).

To compute it, subtract \(6u_0\otimes u_0\) from the twice-differentiated stress. The residual vanishes on the affine ball because \(u_t=u_0\) and \(u_{tt}=2u_0\) there at launch. In the initially empty regions the residual is **not** zero: it is \(2\nabla p\otimes\nabla p\). Pairing it with the pressure-Hessian kernel and integrating the harmonic pressure modes gave a total vacuum contribution to \(\partial_t^2p_{zz}(0,0)\) between \(105434221591/1000\) and \(105436005477/1000\), including the infinite exterior. Turns 5 and 8 included the occupied collars and incident pressure, yielding the smoothed-datum enclosure
\[
76512766\ \le\ \frac{12+\partial_t^2p_{zz}(0,0)}{24}\ \le\ 81591414.
\]
This is an interval computation conditional on the reported calibration, not a Lean proof. It shows an initial loss relative to affine stretch. It supplies **no** lower bound of order \(76512766\,t^4\) out to \(3/5\): that would require controlling the higher-order remainder there.

**Lean-checked result.** For fixed \(T\), the kernel satisfies \(K_{ss}=2K/(1-s)^2\), \(K(T,T)=0\), and \(K_s(T,T)=-1\). Consequently the integrand is exactly \(\partial_s(K_sJ-KJ')\); no absolute-value estimate is used in the identity. The following was the successful turn-1 submission, with exit status 0 and only linter warnings:

```lean
namespace AxialStretch

noncomputable def kernel (T s : ℝ) : ℝ :=
  ((1 - s)^2 / (1 - T) - (1 - T)^2 / (1 - s)) / 3

theorem kernel_nonneg {s T : ℝ} (hs : s ≤ T) (hT : T < 1) :
    0 ≤ kernel T s := by
  have hb : 0 < 1 - T := sub_pos.mpr hT
  have ha : 0 < 1 - s := sub_pos.mpr (hs.trans_lt hT)
  have hc := pow_le_pow_left₀ hb.le (show 1 - T ≤ 1 - s by linarith) 3
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ ha hb).2
  linarith only [hc]

theorem signed_loss {T : ℝ} (ht : 0 ≤ T) (hT : T < 1)
    {J V pzz : ℝ → ℝ}
    (j₀ : J 0 = 1) (v₀ : V 0 = 1)
    (dj : ∀ s ∈ uIcc 0 T, HasDerivAt J (V s) s)
    (dv : ∀ s ∈ uIcc 0 T, HasDerivAt V (-(pzz s) * J s) s)
    (cp : ContinuousOn pzz (uIcc 0 T)) :
    (∫ s in 0..T, kernel T s * J s * (pzz s + 2 / (1 - s)^2)) =
      1 / (1 - T) - J T := by
  have hb : 1 - T ≠ 0 := (sub_pos.mpr hT).ne'
  have ha (s : ℝ) (hs : s ∈ uIcc 0 T) : 1 - s ≠ 0 := by
    rw [uIcc_of_le ht] at hs
    exact (sub_pos.mpr (hs.2.trans_lt hT)).ne'
  have dx (s : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1 <;>
      first | rfl | norm_num [Pi.sub_def, id]
  let B := fun s : ℝ =>
    ((-2) * (1 - s) / (1 - T) - (1 - T)^2 / (1 - s)^2) / 3
  have dk (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (kernel T) (B s) s := by
    convert ((((dx s).pow 2).div_const (1 - T)).sub
      ((hasDerivAt_const s ((1 - T)^2)).div (dx s) (ha s hs))).div_const 3 using 1 <;>
      first | rfl | (dsimp [B, kernel]; field_simp [hb, ha s hs] <;> ring)
  have db (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt B (2 * kernel T s / (1 - s)^2) s := by
    convert ((((dx s).const_mul (-2 : ℝ)).div_const (1 - T)).sub
      ((hasDerivAt_const s ((1 - T)^2)).div ((dx s).pow 2)
        (pow_ne_zero 2 (ha s hs)))).div_const 3 using 1 <;>
      first | rfl | (dsimp [B, kernel]; field_simp [hb, ha s hs] <;> ring)
  have dw (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (fun t => B t * J t - kernel T t * V t)
        (kernel T s * J s * (pzz s + 2 / (1 - s)^2)) s := by
    convert ((db s hs).mul (dj s hs)).sub ((dk s hs).mul (dv s hs)) using 1 <;>
      first | rfl | ring
  have ck : ContinuousOn (kernel T) (uIcc 0 T) :=
    fun s hs => (dk s hs).continuousAt.continuousWithinAt
  have cj : ContinuousOn J (uIcc 0 T) :=
    fun s hs => (dj s hs).continuousAt.continuousWithinAt
  have cr : ContinuousOn (fun s : ℝ => 2 / (1 - s)^2) (uIcc 0 T) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun s hs => pow_ne_zero 2 (ha s hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dw
    (((ck.mul cj).mul (cp.add cr)).intervalIntegrable)]
  simp only [B, kernel, j₀, v₀, sub_zero, one_pow, div_one, mul_one]
  field_simp [hb] <;> ring

theorem doubling_iff {J V pzz : ℝ → ℝ}
    (j₀ : J 0 = 1) (v₀ : V 0 = 1)
    (dj : ∀ s ∈ uIcc 0 (3/5 : ℝ), HasDerivAt J (V s) s)
    (dv : ∀ s ∈ uIcc 0 (3/5 : ℝ), HasDerivAt V (-(pzz s) * J s) s)
    (cp : ContinuousOn pzz (uIcc 0 (3/5 : ℝ))) :
    2 ≤ J (3/5) ↔
      (∫ s in (0 : ℝ)..(3/5), kernel (3/5) s * J s *
        (pzz s + 2 / (1 - s)^2)) ≤ 1/2 := by
  rw [signed_loss (by norm_num) (by norm_num) j₀ v₀ dj dv cp]
  constructor <;> intro h <;> linarith

end AxialStretch
```

The scalar comparison remains useful, but the tested enclosure is exhausted as a route to a completed leg: smaller time steps alone do not recover the signs discarded in the collar estimates. Neither existence through \(3/5\) nor the half-unit bound there was established.
