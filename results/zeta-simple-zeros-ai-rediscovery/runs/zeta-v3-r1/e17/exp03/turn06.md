REPORT:

**The unconditional Lean bound remains \(\kappa=0\).** With the definitions unchanged, the verified theorem is

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The inequality holds at every height: \(-\varepsilon N(T)\le 0\le N_0^*(T)\). The supplied audit for this theorem lists only `propext`, `Classical.choice`, and `Quot.sound`.

**The height-contour shift works for the off-diagonal.** Turn 5 elaborated the integer frequency gap, the Gaussian rectangle estimate, their dyadic combination, and the dual gamma-factor cancellation without `sorry`. The full submission exited unsuccessfully only at the subsequent `grouped_differentiable` theorem, which timed out. The polynomial bound for the explicit truncated Mellin weights below is a paper argument, not a Lean theorem.

### What the rectangle estimate gives

Let \(q,r\) be distinct positive integers with \(qr\le R^2\), \(R\ge0\). If \(q>r\), then \(1\le r\le R\), so
\[
\log(q/r)\ge\log(1+1/r)\ge\frac1{r+1}\ge\frac1{2R}.
\]
The middle inequality is \(\log x\le x-1\) at \(x=r/(r+1)\). Interchanging \(q,r\) proves the bound for \(|\log(q/r)|\).

Write \(\nu=\log(q/r)\). Suppose \(A\) is complex differentiable and \(|A|\le M\) on \(T/2\le\Re z\le5T/2,\ |\Im z|\le H\), with \(T,H>0\). For every \(T\le u\le2T\), the Lean result `dyadic_off_diagonal` gives
\[
\left|\int_{T/2}^{5T/2} A(x)e^{-((x-u)/H)^2+i\nu x}\,dx\right|
\le eMH\left(\pi e^{-H/(2R)}+2e^{-(T/(2H))^2}\right).
\]
Indeed, at \(z=x+iy\) the window has modulus
\[
\exp\!\left((y/H)^2-((x-u)/H)^2-y\nu\right).
\]
Shift to \(y=H\) if \(\nu\ge0\), and to \(y=-H\) otherwise. On the shifted horizontal edge \(y\nu=H|\nu|\); its remaining Gaussian integral is at most \(\pi H\), by \(e^{-s^2}\le(1+s^2)^{-1}\). On each vertical edge \(y\nu\ge0\) and \(|x-u|\ge T/2\). Cauchy's rectangle identity and the triangle inequality give the displayed estimate.

In particular, \(qr\le T^{1.999}\) allows \(R=T^{1999/2000}\). With \(H=T^{3999/4000}\) the bound becomes
\[
eMH\left(\pi e^{-T^{1/4000}/2}+2e^{-T^{1/2000}/4}\right).
\]
Both terms beat every inverse power of \(T\). Thus polynomially many terms, with polynomially bounded coefficients and a uniform polynomial bound for \(M\), still contribute \(O_B(T^{-B})\) for every fixed \(B\).

### Test on the grouped Mellin weight — on paper

Fix \(\sigma>0\), put \(L=(\log T)^2\), and take \(|\alpha|+|\beta|\le C/\log T\). For **complex height** \(t=x+iy\) in the rectangle, set
\[
p=\frac{1/2+\alpha+it}{2},\qquad q=\frac{1/2+\beta-it}{2},\qquad
R_h(p,q)=\frac{\Gamma(p+h)\Gamma(q+h)}{\Gamma(p)\Gamma(q)}.
\]
Use the Mellin line \(w=\sigma+iv,\ |v|\le L\). The direct gamma weight is \(\pi^{-w}R_{w/2}(p,q)\). For the dual weight put \(\delta=-(\alpha+\beta)/2\). The dual prefactor times the dual Mellin gamma weight is **exactly**
\[
\pi^{\alpha+\beta-w}
 R_\delta(p,q)R_{w/2}(p+\delta,q+\delta)
=\pi^{\alpha+\beta-w}R_{(w-\alpha-\beta)/2}(p,q).
\]
Here \(p+\delta=(1/2-\beta+it)/2\) and \(q+\delta=(1/2-\alpha-it)/2\); these are the two intermediate factors that cancel. Their imaginary parts have opposite signs and magnitude \(\asymp T\), so neither is a gamma pole.

For either \(h=w/2\) or \(h=(w-\alpha-\beta)/2\), the following estimates are uniform:

1. For \(z=p,q\), \(|z|\asymp T\), \(|\Re z|\ll H+1\), and \(|\Im z|\asymp T\). Since \(H=o(T)\) and \(|h|\ll_\sigma 1+L\), both \(z\) and \(z+h\) lie in \(|\arg z|\le 3\pi/4\) for all sufficiently large \(T\). In particular all four gamma factors are regular throughout the rectangle.
2. Sectorial Stirling gives
   \[
   \frac{\Gamma(z+h)}{\Gamma(z)}
   =\exp\!\left(h\operatorname{Log}z+
            O_\sigma((1+|h|)^2/T)\right).
   \]
   To see the uniformity, subtract the two log-Stirling expansions. After \(h\operatorname{Log}z\), the main-term difference is \((z+h-\tfrac12)\operatorname{Log}(1+h/z)-h\). Expanding \(\operatorname{Log}(1+h/z)=h/z+O(|h/z|^2)\) bounds this by \(O((|h|+|h|^2)/T)\); the two Stirling remainders are \(O(1/T)\).
3. Since \(\Im p>0>\Im q\),
   \[
   \arg p=\pi/2+O((H+1)/T),\qquad
   \arg q=-\pi/2+O((H+1)/T).
   \]
   Taking the modulus **after pairing** yields
   \[
   |R_h(p,q)|=(|p||q|)^{\Re h}
      \exp\!\left(-\Im h(\arg p+\arg q)+O_\sigma((1+L)^2/T)\right).
   \]
   Now \(L(H+1)/T=o(1)\), and \(2\Re h\) is either \(\sigma\) or \(\sigma-\Re(\alpha+\beta)\). Since \(T^{|\Re(\alpha+\beta)|}\le e^C\), both grouped weights are \(O_{\sigma,C}(T^\sigma)\), including their powers of \(\pi\).

Consequently, for \(n\ge1\), multiplying either weight by \(n^{-w}e^{w^2}/w\) and integrating \(dw/(2\pi i)\) along the truncated line gives an amplitude \(A_n(t)\) with
\[
\sup_{\text{rectangle}}|A_n(t)|\ll_{\sigma,C}(T/n)^\sigma .
\]
Indeed \(|e^{w^2}/w|\le \sigma^{-1}e^{\sigma^2-v^2}\), which has bounded integral. The amplitude is holomorphic near the rectangle: the integrand is holomorphic in \(t\), and the compact \(v\)-segment stays uniformly away from its poles. This verifies the rectangle hypothesis **for these explicit direct and dual truncated weights**, not just for their values on the real axis.

Truncation can be made on the real height axis before deforming. There the real parts of the numerator gamma arguments stay in a compact subinterval of \((0,\infty)\) for fixed \(\sigma>0\) and large \(T\). Vertical-strip Stirling, extended over bounded imaginary parts by continuity, bounds the ratio by
\[
T^{O_{\sigma,C}(1)}(1+|v|)^{O_{\sigma,C}(1)}e^{\pi|\Im h|}.
\]
For the exponential factor, use \(|\Im z|-|\Im(z+h)|\le|\Im h|\) in each of the two gamma ratios. The \(e^{-v^2}\) factor therefore bounds the omitted \(|v|>L\) integral by \(n^{-\sigma}T^{O_{\sigma,C}(1)}e^{-L^2/2}\). This does **not** require the untruncated Mellin integral to be holomorphic on the complex-height rectangle.

**Assessment.** This line is promising for suppressing the off-diagonal: for the stated weights there is no polynomial-growth obstruction from the dual gamma prefactor. It does not evaluate the diagonal or give a lower bound for simple zeros. I did not certify the Stirling estimate, the shifted approximate functional equation with its residues, or the passage from the mollified moment to the simple-zero count in Lean. In particular the numerical moment margin cannot be used here to claim \(\kappa=1/3\).

### Lean source for the successful part of Turn 5

The following is the prefix that elaborated before the timeout, closed at `gamma_regular`. It does not include the failed `grouped_differentiable` declaration.

```lean
namespace GaussianHeight

open Complex Set MeasureTheory

noncomputable section

private theorem adjacent_log {q r : ℕ} (hr : 0 < r) (hlt : r < q) :
    1 / ((r : ℝ) + 1) ≤ Real.log ((q : ℝ) / r) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : (r : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hp : 0 < (r : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hr' hp)
  rw [Real.log_div hr'.ne' hp.ne'] at h
  have he : (r : ℝ) / ((r : ℝ) + 1) - 1 = -(1 / ((r : ℝ) + 1)) := by
    field_simp [hp.ne'] <;> ring
  rw [he] at h
  rw [Real.log_div (hp.trans_le hs).ne' hr'.ne']
  linarith only [h, Real.log_le_log hp hs]

private theorem ordered_gap {q r : ℕ} {R : ℝ} (hr : 0 < r) (hlt : r < q)
    (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ Real.log ((q : ℝ) / r) := by
  have h1 : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hle : (r : ℝ) ≤ q := by exact_mod_cast hlt.le
  have hs := (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r : 0 ≤ (r : ℝ))).trans hprod
  have hrR : (r : ℝ) ≤ R := by
    by_contra! hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) (show 0 < (r : ℝ) + R by linarith)]
  exact (one_div_le_one_div_of_le (by linarith : 0 < (r : ℝ) + 1)
    (by linarith : (r : ℝ) + 1 ≤ 2 * R)).trans (adjacent_log hr hlt)

theorem integer_frequency_gap {q r : ℕ} {R : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hne : q ≠ r) (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ |Real.log ((q : ℝ) / r)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    calc
      _ ≤ Real.log ((r : ℝ) / q) := ordered_gap hq h hR (by simpa [mul_comm] using hprod)
      _ = -Real.log ((q : ℝ) / r) := by
        rw [Real.log_div hr'.ne' hq'.ne', Real.log_div hq'.ne' hr'.ne']
        ring
      _ ≤ _ := neg_le_abs _
  · exact (ordered_gap hr h hR hprod).trans (le_abs_self _)

def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

def window (u H ν : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((z - (u : ℂ)) * ((H⁻¹ : ℝ) : ℂ)) ^ 2) + z * I * (ν : ℂ))

theorem norm_window (u H ν x y : ℝ) :
    ‖window u H ν (point x y)‖ =
      Real.exp ((y/H)^2 - ((x-u)/H)^2 - y*ν) := by
  rw [window, Complex.norm_exp]
  congr 1
  simp only [div_eq_mul_inv]
  generalize H⁻¹ = j
  simp [point, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem sq_div_le {y H : ℝ} (hH : 0 < H) (hy : |y| ≤ H) :
    (y/H)^2 ≤ 1 := by
  have h : |y/H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH]
    exact (div_le_one hH).mpr hy
  nlinarith only [mul_self_le_mul_self (abs_nonneg (y/H)) h, sq_abs (y/H)]

private theorem edge_norm {f : ℝ → ℂ} {a b C : ℝ}
    (hf : ∀ x ∈ uIcc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hf x (uIoc_subset_uIcc hx)

theorem rectangle_shift (f : ℂ → ℂ) (a b d C : ℝ)
    (hhol : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc 0 d))
    (hl : ∀ y ∈ uIcc 0 d, ‖f (point a y)‖ ≤ C)
    (hr : ∀ y ∈ uIcc 0 d, ‖f (point b y)‖ ≤ C) :
    ‖∫ x in a..b, f (point x 0)‖ ≤
      ‖∫ x in a..b, f (point x d)‖ + 2*C*|d| := by
  let B := ∫ x in a..b, f (point x 0)
  let U := ∫ x in a..b, f (point x d)
  let L := ∫ y in (0 : ℝ)..d, f (point a y)
  let R := ∫ y in (0 : ℝ)..d, f (point b y)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (⟨a, 0⟩ : ℂ) (⟨b, d⟩ : ℂ) hhol
  change ((B - U) + I • R) - I • L = 0 at he
  have hid : B = (U - I • R) + I • L := by linear_combination he
  have hL : ‖L‖ ≤ C * |d| := by simpa [L] using edge_norm hl
  have hR : ‖R‖ ≤ C * |d| := by simpa [R] using edge_norm hr
  change ‖B‖ ≤ ‖U‖ + 2*C*|d|
  calc
    ‖B‖ = ‖(U - I • R) + I • L‖ := congrArg (fun z : ℂ => ‖z‖) hid
    _ ≤ ‖U - I • R‖ + ‖I • L‖ := norm_add_le _ _
    _ ≤ (‖U‖ + ‖I • R‖) + ‖I • L‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by
      simp only [norm_smul, Complex.norm_I, one_mul]
      linarith only [hL, hR]

private theorem gaussian_mass {a b u H : ℝ} (hab : a ≤ b) (hH : 0 < H) :
    (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) ≤ H * Real.pi := by
  let v := fun x : ℝ => (x-u)/H
  let g := fun x : ℝ => 1/(1+(v x)^2)
  have hden : Continuous (fun x : ℝ => 1+(v x)^2) := by dsimp [v]; fun_prop
  have hc : Continuous g := continuous_const.div hden
    (fun x => (show (0 : ℝ) < 1+(v x)^2 by positivity).ne')
  have he : Continuous (fun x : ℝ => Real.exp (-(v x)^2)) := by dsimp [v]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun t => H * Real.arctan (v t)) (g x) x := by
    have hv : HasDerivAt v (1/H) x := ((hasDerivAt_id x).sub_const u).div_const H
    convert ((Real.hasDerivAt_arctan (v x)).comp x hv).const_mul H using 1 <;>
      first | rfl | (dsimp only [g]; field_simp [hH.ne'] <;> ring)
  calc
    _ ≤ ∫ x in a..b, g x := by
      apply intervalIntegral.integral_mono_on hab (he.intervalIntegrable a b)
        (hc.intervalIntegrable a b)
      intro x _
      change Real.exp (-(v x)^2) ≤ 1/(1+(v x)^2)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp ((v x)^2)])
    _ = H * Real.arctan (v b) - H * Real.arctan (v a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)
    _ = H * (Real.arctan (v b) - Real.arctan (v a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [Real.arctan_lt_pi_div_two (v b), Real.neg_pi_div_two_lt_arctan (v a)]) hH.le

set_option maxHeartbeats 1200000 in
theorem gaussian_rectangle {a b u D H ν M : ℝ} (A : ℂ → ℂ)
    (hab : a ≤ b) (hH : 0 < H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ha : D ≤ |a-u|) (hb : D ≤ |b-u|)
    (hhol : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → DifferentiableAt ℂ A z)
    (hbd : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → ‖A z‖ ≤ M) :
    ‖∫ x in a..b, A (point x 0) * window u H ν (point x 0)‖ ≤
      M * Real.exp (1-H*|ν|) * (H*Real.pi) +
      2 * (M * Real.exp (1-(D/H)^2)) * H := by
  let d : ℝ := if 0 ≤ ν then H else -H
  have hd : |d| = H := by by_cases h : 0 ≤ ν <;> simp [d, h, abs_of_pos hH]
  have hphase : d*ν = H*|ν| := by
    by_cases h : 0 ≤ ν
    · simp [d, h, abs_of_nonneg h]
    · simp [d, h, abs_of_neg (lt_of_not_ge h)]
  have hyr {y : ℝ} (hy : y ∈ uIcc 0 d) : |y| ≤ H ∧ 0 ≤ y*ν := by
    by_cases h : 0 ≤ ν
    · rw [show d = H from if_pos h, uIcc_of_le hH.le] at hy
      exact ⟨by simpa only [abs_of_nonneg hy.1] using hy.2, mul_nonneg hy.1 h⟩
    · rw [show d = -H from if_neg h, uIcc_of_ge (neg_nonpos.mpr hH.le)] at hy
      exact ⟨by rw [abs_of_nonpos hy.2]; linarith only [hy.1],
        mul_nonneg_of_nonpos_of_nonpos hy.2 (le_of_not_ge h)⟩
  let f := fun z : ℂ => A z * window u H ν z
  have hf {z : ℂ} (hx : z.re ∈ uIcc a b) (hy : |z.im| ≤ H) :
      DifferentiableAt ℂ f z := by
    apply (hhol z hx hy).mul
    unfold window
    fun_prop
  have hpt {x y : ℝ} (hx : x ∈ uIcc a b) (hy : |y| ≤ H) :
      ‖f (point x y)‖ ≤ M * Real.exp (1 - ((x-u)/H)^2 - y*ν) := by
    dsimp only [f]
    rw [norm_mul, norm_window]
    apply mul_le_mul (hbd _ (by simpa [point] using hx) (by simpa [point] using hy))
      (Real.exp_le_exp.mpr (by linarith only [sq_div_le hH hy])) (Real.exp_pos _).le hM
  have hv {x : ℝ} (hx : x ∈ uIcc a b) (hDx : D ≤ |x-u|) (y : ℝ) (hy : y ∈ uIcc 0 d) :
      ‖f (point x y)‖ ≤ M * Real.exp (1-(D/H)^2) := by
    have hs : D/H ≤ |(x-u)/H| := by
      rw [abs_div, abs_of_pos hH]
      exact div_le_div_of_nonneg_right hDx hH.le
    apply (hpt hx (hyr hy).1).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    nlinarith only [(hyr hy).2, sq_abs ((x-u)/H),
      mul_self_le_mul_self (div_nonneg hD hH.le) hs]
  have hr := rectangle_shift f a b d (M * Real.exp (1-(D/H)^2))
    (fun z hz => (hf hz.1 (hyr hz.2).1).differentiableWithinAt)
    (hv left_mem_uIcc ha) (hv right_mem_uIcc hb)
  rw [hd] at hr
  refine hr.trans (add_le_add_left ?_ _)
  let P := M * Real.exp (1-H*|ν|)
  have hcpt : Continuous (fun t : ℝ => point t d) := by unfold point; fun_prop
  have hc : ContinuousOn (fun t : ℝ => f (point t d)) (uIcc a b) := by
    intro x hx
    have h := hf (z := point x d) (by simpa [point] using hx) (by simpa [point] using hd.le)
    have h₁ : ContinuousAt (fun t : ℝ => point t d) x := hcpt.continuousAt
    have h₂ : ContinuousAt (fun t : ℝ => f (point t d)) x :=
      Filter.Tendsto.comp h.continuousAt h₁
    exact h₂.continuousWithinAt
  have hg : Continuous (fun x : ℝ => Real.exp (-(((x-u)/H)^2))) := by fun_prop
  calc
    _ ≤ ∫ x in a..b, ‖f (point x d)‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, P * Real.exp (-(((x-u)/H)^2)) := by
      apply intervalIntegral.integral_mono_on hab hc.norm.intervalIntegrable
        ((continuous_const.mul hg).intervalIntegrable a b)
      intro x hx
      rw [← uIcc_of_le hab] at hx
      apply (hpt hx hd.le).trans
      have hs : 1 - ((x-u)/H)^2 - d*ν = (1-H*|ν|) + -(((x-u)/H)^2) := by
        rw [hphase]; ring
      rw [hs, Real.exp_add]
      exact le_of_eq (mul_assoc _ _ _).symm
    _ = P * (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_mass hab hH) (mul_nonneg hM (Real.exp_pos _).le)

theorem dyadic_off_diagonal {T H M R u : ℝ} {q r : ℕ}
    (A : ℂ → ℂ) (hT : 0 < T) (hH : 0 < H) (hM : 0 ≤ M) (hu : u ∈ Icc T (2*T))
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) (hR : 0 ≤ R) (hprod : (q : ℝ)*r ≤ R^2)
    (hhol : ∀ z : ℂ, z.re ∈ uIcc (T/2) (5*T/2) → |z.im| ≤ H → DifferentiableAt ℂ A z)
    (hbd : ∀ z : ℂ, z.re ∈ uIcc (T/2) (5*T/2) → |z.im| ≤ H → ‖A z‖ ≤ M) :
    ‖∫ x in T/2..5*T/2,
        A (point x 0) * window u H (Real.log ((q : ℝ)/r)) (point x 0)‖ ≤
      M * Real.exp (1-H/(2*R)) * (H*Real.pi) +
      2 * (M * Real.exp (1-((T/2)/H)^2)) * H := by
  have ha : T/2 ≤ |T/2-u| := by
    rw [abs_of_nonpos (by linarith [hu.1] : T/2-u ≤ 0)]
    linarith [hu.1]
  have hb : T/2 ≤ |5*T/2-u| := by
    rw [abs_of_nonneg (by linarith [hu.2] : 0 ≤ 5*T/2-u)]
    linarith [hu.2]
  refine (gaussian_rectangle (ν := Real.log ((q : ℝ)/r)) A (by linarith) hH hM
    (half_pos hT).le ha hb hhol hbd).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hH.le Real.pi_pos.le)
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  have hg := mul_le_mul_of_nonneg_left (integer_frequency_gap hq hr hne hR hprod) hH.le
  rw [← mul_one_div H (2*R)] <;> linarith only [hg]

def gammaPairRatio (p q v : ℂ) : ℂ :=
  (Complex.Gamma (p+v) * Complex.Gamma (q+v)) / (Complex.Gamma p * Complex.Gamma q)

theorem group_dual (p q δ w : ℂ)
    (hmid : Complex.Gamma (p+δ) * Complex.Gamma (q+δ) ≠ 0) :
    gammaPairRatio p q δ * gammaPairRatio (p+δ) (q+δ) w =
      gammaPairRatio p q (δ+w) := by
  have cancel (A B C : ℂ) (hB : B ≠ 0) : B/A * (C/B) = C/A := by
    calc
      _ = (B/B) * (C/A) := by ring
      _ = _ := by rw [div_self hB, one_mul]
  unfold gammaPairRatio
  rw [← add_assoc p δ w, ← add_assoc q δ w]
  exact cancel _ _ _ hmid

private theorem gamma_regular {s : ℂ} (h : s.im ≠ 0) :
    DifferentiableAt ℂ Complex.Gamma s ∧ Complex.Gamma s ≠ 0 := by
  have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n he
    exact h (by simpa using congrArg Complex.im he)
  constructor
  · first | exact Complex.differentiableAt_Gamma s hn | exact Complex.differentiableAt_Gamma hn | exact?
  · first | exact Complex.Gamma_ne_zero s hn | exact Complex.Gamma_ne_zero hn | exact?

end
end GaussianHeight
```
