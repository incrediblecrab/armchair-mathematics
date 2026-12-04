REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed eight-node refutation test is exhausted for these two bands.** For the prescribed minorant \(g=\log 8\), exact rational interval arithmetic gives
\[
v^{\mathsf T}A(g)v>10^{-10}\|v\|_2^2\qquad(v\ne0).
\]
More generally, for **every** valid nonnegative boundary minorant supported on \(14\le |t|\le15\), including nonconstant ones, the same eight nodes satisfy
\[
v^{\mathsf T}A(g)v>10^{-11}\|v\|_2^2\qquad(v\ne0).
\]
Thus changing the profile on these bands cannot produce a negative vector. This is a finite exclusion, not evidence sufficient to prove `P`. The interval certificates are external to Lean. The compiled Lean lemmas and the remaining formal gaps are distinguished below.

### Boundary estimate

Put \(s=\tfrac12+it\), \(B=\texttt{pickZetaB}\), and \(b(u)=\tfrac16-\{u\}(1-\{u\})\). For integer \(N\ge1\), write \(R_N(s)=\int_N^\infty b(u)u^{-s-2}\,du\). The identity used was
\[
\zeta(s)=\sum_{n=1}^{N-1}n^{-s}
 +N^{-s}\left(\frac{N}{s-1}+\frac12+\frac{s}{12N}\right)
 -\frac{s(s+1)}2 R_N(s).
\]
Indeed, for \(f(u)=u^{-s}\), integrating twice by parts on \([k,k+1]\) gives
\[
\frac12\int_k^{k+1} b f''
=\frac{f'(k+1)-f'(k)}{12}
 -\frac{f(k+1)+f(k)}2+\int_k^{k+1}f .
\]
Summing first for \(\Re s>1\) gives the identity there. Since \(|b|\le1/6\), the remainder converges locally uniformly on \(\Re s>-1\), giving the asserted continuation away from \(1\).

On the critical line, \(|R_N(s)|\le N^{-3/2}/9\). Take \(N=4\). On the requested bands, \(|s|\le16\), \(|s+1|\le17\), \(|s-1|\ge14\); also \(2^{-1/2},3^{-1/2}\le3/4\). Hence
\[
|\zeta(s)|\le
\frac52+\frac12\left(\frac27+\frac12+\frac{16}{48}\right)
+\frac{16\cdot17}{2\cdot72}
=\frac{1247}{252}<5.
\]
Since \(|s-1|=|s|\ge14\), this gives \(|B(s)|=|\zeta(s)|/(4|s|)<1/8\). Thus \(\log 8\) is a valid minorant there, interpreting \(-\log|B|=+\infty\) at a boundary zero. Lean checked the remainder bound and the implication from the displayed Euler–Maclaurin identity; the identification of that identity with Mathlib’s `riemannZeta` was proved on paper, not in Lean.

### Why the test is necessary under `P`

Let \(x_j=2j-\tfrac12\), \(h_j=-\log B(2j)\), \(d\nu(t)=g(t)\,dt/\pi\), and \(q_j(t)=x_j/(x_j^2+t^2)\). The corrected data are \(H_j=h_j-\int q_j\,d\nu\). In particular, for a constant \(c\) on the two bands,
\[
\int q_j\,d\nu
=\frac{2c}{\pi}\left(\arctan(15/x_j)-\arctan(14/x_j)\right)
=\frac{2c}{\pi}\arctan\frac{x_j}{x_j^2+210}.
\]

The bounded-symbol and harmonic steps are as follows. Partial summation of the Dirichlet series gives
\[
\zeta(s)=\frac{s}{s-1}-s\int_1^\infty\{u\}u^{-s-1}\,du,
\]
initially for \(\Re s>1\), then for \(\Re s>0\), \(s\ne1\), by local uniform convergence of the integral. The integral has norm at most \(1/\Re s\). Consequently \(B\) extends holomorphically with \(B(1)=1/4\); for \(\sigma=\Re s>1/2\), using \(|s-1|<|s|\) gives
\[
|B(s)|\le \frac{1}{4|s|}+\frac{|s-1|}{4|s|\sigma}<1 .
\]
In particular zero is a valid minorant outside the bands.

Write \(u(s)=-\log|B(s)|\). At any interior nonzero of \(B\), Jensen’s inequality on disks conformally centered at that point bounds each circular mean of \(u\) by its center value. Taking radii up to one and applying Fatou to \(u\ge0\) gives
\[
u(\tfrac12+x+iy)\ \ge\ \int\frac{x}{x^2+(y-t)^2}\,d\nu(t)
\]
for every valid \(g\ge0\). This domination does **not** require `P`. Under `P`, \(B\) has no interior zero, so \(u\) is harmonic and subtracting the Poisson integral leaves a nonnegative harmonic function.

Its values at the real nodes therefore have the representation
\[
H_j=a x_j+\int q_j\,d\mu,\qquad a\ge0,\quad\mu\ge0.
\]
To see the possible \(a x_j\) term, transfer the residual harmonic function to the unit disk by \(w=(z-1)/(z+1)\), \(z=s-\tfrac12\). The measures given by its values on circles times normalized angular measure have constant finite mass by the mean value property. A weak limit as the radii increase to one represents the function by the disk Poisson formula. At \(z=x>0\), the kernel at the boundary point corresponding to \(it\) is \((1+t^2)x/(x^2+t^2)\); at the point corresponding to infinity it is \(x\). Absorb \(1+t^2\) into \(\mu\) and take \(a\) to be the mass at infinity.

The final positivity step has a short exact identity:
\[
K_{jk}(t):=\frac{q_j(t)+q_k(t)}{x_j+x_k}
=\frac{x_jx_k+t^2}{(x_j^2+t^2)(x_k^2+t^2)}.
\]
This is the sum of two rank-one positive semidefinite matrices, from the columns \(x_j/(x_j^2+t^2)\) and \(t/(x_j^2+t^2)\). Thus \(A(g)_{jk}=(H_j+H_k)/(x_j+x_k)\) is positive semidefinite under `P`. Lean checked this last implication from the measure representation, not the entire implication from `P`.

### Exact finite certificates

For the proposed \(c=\log 8\), turn 1 enclosed all eight unpivoted elimination pivots of \(A(c)-10^{-10}I\). In units of \(10^{-15}\), their lower endpoints rounded down were
\[
1510355334810642,\quad122544357261186,\quad8977622986372,\quad
606058391116,\quad40501072096,\quad2659282012,\quad170301317,\quad4784612.
\]
Each corresponding upper endpoint rounded up is one greater. All pivots are positive, proving strict positive definiteness of the **shifted** matrix. The calculation used the Bernoulli formula for the eight even zeta values, Machin’s formula for \(\pi\), alternating arctangent bounds, and the positive series for \(\log y=2\operatorname{atanh}((y-1)/(y+1))\) after reduction to \(1\le y\le2\). Arithmetic endpoints were rounded outwards to multiples of \(2^{-180}\).

Even optimizing the constant cannot work. Turn 6 at \(s=\tfrac12+15i\), using the identity above with \(N=16\), gave
\[
468787/10^6\ \le\ \Im\zeta(s)\ \le\ 941010/10^6 .
\]
Here the remainder contribution is at most \(17/72\); the finite sum was enclosed by sine and cosine series at \(15\log(n)/64\), followed by six squarings. Hence \(|B(s)|>1/256\), since \(|s|<16\). Continuity at this endpoint forces even an almost-everywhere valid band constant to be less than \(\log256\). The shifted matrix still passed at \(c=\log256\), with last pivot at least \(4563416\cdot10^{-15}\). In contrast, the transition from positive definite to indefinite for the *unrestricted* constant is bracketed by
\[
53.614130<c_{\rm crit}<53.614131 .
\]
Both bracket endpoints were tested by rational interval elimination. Monotonicity follows from \(K(t)\succeq0\).

For **nonconstant** profiles, two interior evaluations bound how much boundary data can be subtracted. Take \(s_\pm=\tfrac32\pm\tfrac{29}{2}i\). Absolute convergence of the reciprocal Dirichlet series gives
\[
|1/\zeta(s_\pm)|\le\zeta(3/2)\le1+\int_1^\infty u^{-3/2}\,du=3.
\]
Since \(|s_\pm-1|>14\) and \(|s_\pm|^2=425/2\), one has \(|B(s_\pm)|>1/256\). At each point the Poisson kernel, with \(1/\pi\) absorbed into \(\nu\), is at least \(4/5\) throughout its matching band. The two domination inequalities therefore give
\[
\nu(\mathbb R)<\frac52\log256=20\log2<14 .
\]

Turn 7 certified a rational positive definite \(R\) with \(A(0)\succeq R+10^{-11}I\). Specifically, scale the lower endpoints of the entry intervals of \(A(0)\) by \(10^{40}\), take floors, subtract \(10^{29}+16\) from each diagonal, and divide by \(10^{40}\). All eight leading principal determinants of the integer matrix were positive. Each unshifted entry had rounding error between \(0\) and \(2\cdot10^{-40}\); the extra diagonal \(16\cdot10^{-40}\) dominates the seven off-diagonal errors in each row.

For this \(R\), the same computation established
\[
m:=\sup_{14\le |t|\le15}\operatorname{tr}(R^{-1}K(t))
\le 55492/10^6,\qquad 14m\le776877/10^6 .
\]
This was a whole-interval bound, not a sample grid. With \(u_j=4j-1\), \(y=4t^2\), the entries of \(K\) are \(4(u_ju_k+y)/((u_j^2+y)(u_k^2+y))\). Substitute \(y=(784+900z)/(1+z)\), \(z\ge0\). The common denominator of the trace is, up to a positive constant,
\[
\prod_j\bigl(u_j^2+784+(u_j^2+900)z\bigr)^2 .
\]
Its coefficients are positive, so the maximum ratio of corresponding numerator and denominator coefficients bounds the function everywhere, including the endpoint by continuity. The coefficients were computed with the integer adjugate and determinant defining \(R^{-1}\).

Finally, \(R^{-1/2}K(t)R^{-1/2}\) is positive semidefinite, so its largest eigenvalue is at most its trace. Hence \(K(t)\preceq mR\) throughout the bands and
\[
A(g)=A(0)-\int K\,d\nu
\succeq 10^{-11}I+(1-14m)R
\succ 10^{-11}I .
\]
This explains *why* the finite search failed: even concentrating all allowable boundary mass where it most affects these nodes cannot change the sign. The result does not cover more nodes or other bands.

### Lean text that compiled

The following two blocks compiled in turns 4 and 5, respectively, in the supplied environment. No separate axiom audit was performed. Neither block declares either answer theorem.

```lean
open MeasureTheory Set
open scoped BigOperators

theorem pick_band_minorant_of_zeta_bound {t : ℝ} (ht : 14 ≤ |t|)
    (hζ : ‖riemannZeta (⟨1 / 2, t⟩ : ℂ)‖ < 5) :
    ‖pickZetaB (⟨1 / 2, t⟩ : ℂ)‖ < 1 / 8 := by
  let s : ℂ := ⟨1 / 2, t⟩
  have hre : s.re = 1 / 2 := rfl
  have h1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    norm_num at hre
  have hn : 14 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have he : ‖s - 1‖ = ‖s‖ := by
    have hh : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero, hre]
      ring
    nlinarith only [hh, norm_nonneg (s - 1), norm_nonneg s]
  change ‖riemannZeta s‖ < 5 at hζ
  change ‖pickZetaB s‖ < 1 / 8
  rw [pickZetaB, if_neg h1, norm_div, norm_mul, norm_mul, norm_pow, he,
    show ‖(4 : ℂ)‖ = 4 by norm_num, div_lt_iff₀ (by positivity : 0 < 4 * ‖s‖ ^ 2)]
  nlinarith only [mul_pos (by linarith only [hn] : 0 < ‖s‖)
    (by linarith only [hn, hζ] : 0 < ‖s‖ / 2 - ‖riemannZeta s‖)]

theorem pick_positive_measure_form {ι : Type*} [Fintype ι]
    (x H v : ι → ℝ) (hx : ∀ i, 0 < x i)
    (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ i, Integrable (fun t : ℝ => x i / (x i ^ 2 + t ^ 2)) μ)
    (hH : ∀ i, H i = a * x i + ∫ t : ℝ, x i / (x i ^ 2 + t ^ 2) ∂μ) :
    0 ≤ ∑ i, ∑ j, v i * v j * ((H i + H j) / (x i + x j)) := by
  classical
  let q (i : ι) (t : ℝ) := x i / (x i ^ 2 + t ^ 2)
  let W (i j : ι) := v i * v j / (x i + x j)
  let K (i j : ι) (t : ℝ) := W i j * (q i t + q j t)
  have hK (i j : ι) : Integrable (K i j) μ :=
    ((hi i).add (hi j)).const_mul _
  have split_entry (i j : ι) :
      v i * v j * ((H i + H j) / (x i + x j)) =
        a * (v i * v j) + ∫ t, K i j t ∂μ := by
    dsimp only [K, W, q]
    rw [integral_const_mul, integral_add (hi i) (hi j), hH i, hH j]
    field_simp [(add_pos (hx i) (hx j)).ne'] <;> ring
  have pos_kernel (t : ℝ) : 0 ≤ ∑ i, ∑ j, K i j t := by
    let f (i : ι) := v i * x i / (x i ^ 2 + t ^ 2)
    let g (i : ι) := v i * t / (x i ^ 2 + t ^ 2)
    have hd (i : ι) : x i ^ 2 + t ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hx i)) (sq_nonneg t)).ne'
    have h (i j : ι) : K i j t = f i * f j + g i * g j := by
      dsimp only [K, W, q, f, g]
      field_simp [hd, (add_pos (hx i) (hx j)).ne'] <;> ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have exch (F : ι → ℝ → ℝ) (hF : ∀ i, Integrable (F i) μ) (S : Finset ι) :
      Integrable (fun t => ∑ i ∈ S, F i t) μ ∧
        (∫ t, ∑ i ∈ S, F i t ∂μ) = ∑ i ∈ S, ∫ t, F i t ∂μ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hn ih =>
      simp only [Finset.sum_insert hn]
      exact ⟨(hF i).add ih.1, (integral_add (hF i) ih.1).trans
        (congrArg (fun b : ℝ => (∫ t, F i t ∂μ) + b) ih.2)⟩
  have row (i : ι) := exch (K i) (hK i) Finset.univ
  have allRows := exch (fun i t => ∑ j, K i j t) (fun i => (row i).1) Finset.univ
  calc
    0 ≤ a * ((∑ i, v i) * (∑ i, v i)) + ∫ t, ∑ i, ∑ j, K i j t ∂μ :=
      add_nonneg (mul_nonneg ha (mul_self_nonneg _)) (integral_nonneg pos_kernel)
    _ = ∑ i, ∑ j, v i * v j * ((H i + H j) / (x i + x j)) := by
      rw [allRows.2]
      simp only [(row _).2, split_entry, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]

theorem pick_poisson_interval {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (∫ t in a..b, x / (x^2 + t^2)) = Real.arctan (b/x) - Real.arctan (a/x) := by
  have hd (t : ℝ) : 0 < x^2 + t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg t)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have h := (Real.hasDerivAt_arctan (t / x)).comp t ((hasDerivAt_id t).div_const x)
    have he : 1 / (1 + (t / x)^2) * (1 / x) = x / (x^2 + t^2) := by
      field_simp [hx.ne', (hd t).ne', (show 0 < 1 + (t / x)^2 by positivity).ne'] <;> ring
    rwa [← he]
  · exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (hd t).ne')).intervalIntegrable a b
```

```lean
open MeasureTheory Set

noncomputable def pickBandB₂ (x : ℝ) : ℝ :=
  1 / 6 - Int.fract x * (1 - Int.fract x)

noncomputable def pickBandRem (s : ℂ) : ℂ :=
  ∫ x in Ioi (4 : ℝ), (pickBandB₂ x : ℂ) * (x : ℂ) ^ (-s - 2)

theorem pick_band_rem_bound {s : ℂ} (hre : s.re = 1 / 2) :
    ‖pickBandRem s‖ ≤ 1 / 72 := by
  let b : ℝ := -5 / 2
  have hb : b < -1 := by norm_num [b]
  have he : b + 1 = -(3 : ℝ) / 2 := by norm_num [b]
  have hp : (4 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / 8 := by
    rw [show -(3 : ℝ) / 2 = (1/2 : ℝ) * (-3 : ℝ) by norm_num,
      Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ)), ← Real.sqrt_eq_rpow]
    norm_num
  have hpoly (x : ℝ) : |pickBandB₂ x| ≤ 1/6 := by
    have h := mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
    unfold pickBandB₂
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (Int.fract x - 1/2)], by linarith⟩
  have hexp : (-s - 2).re = b := by norm_num [Complex.sub_re, hre, b]
  have hi := integrableOn_Ioi_rpow_of_lt hb (by norm_num : 0 < (4 : ℝ))
  calc
    ‖pickBandRem s‖ ≤ ∫ x in Ioi (4 : ℝ), (1/6 : ℝ) * x ^ b := by
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioi : MeasurableSet (Ioi (4 : ℝ)))] with x hx
      have hx0 : 0 < x := lt_trans (by norm_num : 0 < (4 : ℝ)) hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, hexp]
      exact mul_le_mul_of_nonneg_right (hpoly x) (Real.rpow_nonneg hx0.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hb (by norm_num : 0 < (4 : ℝ))]
      simp only [he, hp]
      norm_num [b]

theorem pick_band_bound_of_em_four {s : ℂ} (hre : s.re = 1 / 2)
    (hl : 14 ≤ |s.im|) (hu : |s.im| ≤ 15)
    (hem : riemannZeta s = 1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s) +
      (4 : ℂ)^(-s) * (4/(s-1) + 1/2 + s/48) - s*(s+1)/2 * pickBandRem s) :
    ‖riemannZeta s‖ < 5 := by
  have hn : ‖s‖ ≤ 16 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    rw [hre]; norm_num; linarith)
  have hn' : ‖s + 1‖ ≤ 17 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
  have hden : 14 ≤ ‖s - 1‖ := hl.trans (by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - 1))
  have hrat : ‖(4 : ℂ)/(s-1)‖ ≤ 2/7 := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by linarith only [hden])]
    linarith
  have hpow (x : ℝ) (hx : 0 < x) : ‖(x : ℂ)^(-s)‖ = (Real.sqrt x)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hre,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hb (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ)^(-s)‖ ≤ 3/4 := by
    have hp : 0 < x := by linarith
    have hh : 4/3 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    rw [hpow x hp, ← one_div, div_le_iff₀ (Real.sqrt_pos.2 hp)]
    linarith
  have h₂ : ‖(2 : ℂ)^(-s)‖ ≤ 3/4 := by simpa using hb 2 (by norm_num)
  have h₃ : ‖(3 : ℂ)^(-s)‖ ≤ 3/4 := by simpa using hb 3 (by norm_num)
  have h₄ : ‖(4 : ℂ)^(-s)‖ = 1/2 := by
    convert hpow 4 (by norm_num) using 1 <;> norm_num
  let A : ℂ := 1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s)
  have hA : ‖A‖ ≤ 5/2 := by
    dsimp only [A]
    have h := norm_add_le (1 : ℂ) ((2 : ℂ)^(-s))
    rw [norm_one] at h
    linarith only [h, h₂, h₃, norm_add_le (1 + (2 : ℂ)^(-s)) ((3 : ℂ)^(-s))]
  let U : ℂ := 4/(s-1) + 1/2 + s/48
  have hU : ‖U‖ ≤ 2/7 + 1/2 + 16/48 := by
    have h := norm_add_le ((4 : ℂ)/(s-1)) (1/2)
    have h' := norm_add_le ((4 : ℂ)/(s-1) + 1/2) (s/48)
    rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]] at h
    rw [norm_div, show ‖(48 : ℂ)‖ = 48 by norm_num] at h'
    change ‖4/(s-1) + 1/2 + s/48‖ ≤ _
    linarith only [h, h', hrat, hn]
  have hR : ‖s*(s+1)/2 * pickBandRem s‖ ≤ (16*17/2)*(1/72) := calc
    _ = ‖s‖ * ‖s+1‖ / 2 * ‖pickBandRem s‖ := by norm_num [norm_mul, norm_div]
    _ ≤ _ := mul_le_mul (by gcongr) (pick_band_rem_bound hre) (norm_nonneg _) (by norm_num)
  change riemannZeta s = A + (4 : ℂ)^(-s) * U - s*(s+1)/2 * pickBandRem s at hem
  rw [hem]
  have hm := norm_add_le A ((4 : ℂ)^(-s) * U)
  rw [norm_mul, h₄] at hm
  linarith only [norm_sub_le (A + (4 : ℂ)^(-s) * U) (s*(s+1)/2 * pickBandRem s),
    hA, hm, hU, hR]
```
