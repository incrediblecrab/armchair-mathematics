REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The proposed \(8\times8\) Pick matrix is strictly positive definite: exact interval arithmetic gives
\[
2^{-33}<\lambda_{\min}(K_8)<2^{-32}.
\]
The test also passes through \(128\) even nodes, even after applying the **sharp** constant lower bound for \(\Re(-\log B)\). Thus no real or rational vector supported on these nodes refutes \(P\).

**Finite certificates.** Write \(C_{jk}=1/(2j+2k-1)\), \(K_N(c)_{jk}=(h_j+h_k-2c)C_{jk}\), and let \(c_N\) be the largest \(c\) for which \(K_N(c)\) is positive semidefinite. The following endpoints are exact rationals:

| \(N\) | Lower bound for \(c_N\) | Upper bound for \(c_N\) |
|---:|---:|---:|
| 8 | 1.2232981920 | 1.2232981921 |
| 16 | 1.05864575 | 1.05864576 |
| 32 | 0.93731719 | 0.93731720 |
| 64 | 0.84242121 | 0.84242122 |
| 128 | 0.76816251 | 0.76816252 |

For an explicit enclosure of every requested matrix entry, put \(D=10^{24}\). Turn 1 certified \(m_j\le D h_j<m_j+1\), where \(m\), in node order, is
```text
2274888419769035890194551  2981160921624226535342920
3343180999539241954889943  3595198229116836214994924
3793245888906093543389965  3957966331618541871402939
4099398416629402847194705  4223406322354606912923965
```
Thus \(D(2j+2k-1)K_{jk}\in[m_j+m_k,m_j+m_k+2)\). The computation used Euler’s even-zeta formula, Machin’s arctangent formula for \(\pi\), and the series for \(2\operatorname{arctanh}t\) to enclose logarithms. For \(K_8\), rounding the samples down changes any quadratic form by at most \(8\|v\|_2^2/D\). After accounting for this error, exact shifted elimination gave eight positive pivots at the lower eigenvalue endpoint and seven positive pivots followed by a negative pivot at the upper endpoint. For the larger matrices, turn 4 used the Schur recursion with outward-rounded 1800-bit intervals; an interval touching a decision boundary was not counted as a certificate. These are external arithmetic certificates, not Lean proofs.

**Why the negative shifted tests do not refute \(P\).** Let \(J(s)=\int_1^\infty \{x\}x^{-s-1}\,dx\). For \(\Re s>1\), integrating the floor function gives \(\zeta(s)=s/(s-1)-sJ(s)\). Since \(J\) is holomorphic for \(\Re s>0\) by domination on compact subsets, the identity continues there away from \(1\). Consequently the filled function satisfies
\[
4B(s)=1/s-J(s)+J(s)/s
=\int_1^\infty\left(1-\{x\}+\int_1^x\frac{\{u\}}u\,du\right)x^{-s-1}\,dx.
\]
The last equality follows by absolute Fubini: integrating \(x^{-s-1}\) from \(u\) to infinity gives \(u^{-s}/s\). The kernel in parentheses is strictly positive and at most \(1+\log x\). Hence \(|B(s)|\le B(\Re s)\), and \(B(\sigma)\) is strictly decreasing for real \(\sigma>0\). The sharp supremum on the open half-plane is therefore \(B(1/2)\), approached along the real axis. Turn 7 certified
\[
\begin{aligned}
0.73017725440479340&<B(1/2)<0.73017725440479341,\\
0.31446796006116821&<c_*=-\log B(1/2)<0.31446796006116822.
\end{aligned}
\]
This enclosure did not assume \(P\): it used \(4B(1/2)=2+J(1/2)\), integer square-root enclosures on unit intervals up to \(M=256^2\), and a tail between \(M^{-1/2}-M^{-3/2}/12\) and that value plus \(M^{-7/2}/96\). The tail error follows by three integrations by parts against the periodic Bernoulli polynomials, using \(\sup_{[0,1]}|B_4(t)/4!|\le1/720\).

Under \(P\), \(B\) is zero-free on the simply connected half-plane, so \(H=-\log B\) has a holomorphic branch real on the real axis, where \(B>0\). Then \(\Re H>c_*\), and half-plane Pick positivity applied to \(H-c_*\) requires \(K_N(c_*)\succeq0\). No larger constant is globally valid, even on the real axis. Since \(c_*<0.76816251<c_{128}\), the 128-node matrix passes this strongest valid scalar shift. Here monotonicity in \(c\) follows because \(C\) is positive definite: it is the Gram matrix of the independent monomials \(t^{2j-1}\) in \(L^2[0,1]\).

**What remains open on this line.** There is an all-sizes criterion on paper:
\[
P\ \Longrightarrow\ c_N\downarrow c_*,
\qquad
\neg P\ \Longrightarrow\ c_N\downarrow-\infty.
\]
Indeed, \(c_N\) decreases by restriction to principal submatrices. Suppose its limit \(L\) is finite and take any \(c<L\). Every \(K_N(c)\) is positive definite. The finite Pick interpolation theorem gives a holomorphic positive-real function \(H_N\) with \(H_N(2j)=h_j-c\) for \(j\le N\). The disk-valued transforms \((H_N-1)/(H_N+1)\) have a locally uniformly convergent subsequence by Montel’s theorem. Their common value at \(2\) is strictly inside the disk, so the maximum modulus principle keeps the limit inside the disk. Inverting the transform gives a positive-real \(H\) interpolating all the nodes.

Now \(F=\exp(-c-H)\) is zero-free, bounded by \(e^{-c}\), and agrees with \(B\) at every \(2j\). To see why this forces \(F=B\), fix \(s\) in the half-plane and take an integer \(J\ge\max(1,\lVert s-1\rVert)\). Each zero \(2j\) of the bounded analytic difference \(F-B\) allows division by \(b_j(z)=(z-2j)/(z-1+2j)\) without increasing its supremum norm, by Schwarz’s lemma in the coordinate \(b_j\). Hence
\[
|F(s)-B(s)|\le (e^{-c}+B(1/2))\prod_{j=J}^{J+n-1}|b_j(s)|.
\]
The product tends to zero by the compiled turn 6 lemma below. Thus \(B=F\), which gives both \(P\) and \(c\le c_*\). Letting \(c\uparrow L\) gives \(L\le c_*\); necessity under \(P\) gives the reverse inequality. This proves the stated dichotomy on paper, **not** which alternative holds. The finite refutation test is exhausted at these sizes; the missing result is control of \(c_N\) for unbounded \(N\), or a certified negative form at a larger size.

**Compiled Lean text.** Turns 2 and 6 returned exit 0. The floor-integral representation and its sharp numerical bound above were not formalized; the Lean norm lemma explicitly takes the representation and estimate as hypotheses. No separate axiom audit was performed.

```lean
noncomputable def pickZetaB (s : ℂ) : ℂ :=
  if s = 1 then 1 / 4 else (s - 1) * riemannZeta s / (4 * s ^ 2)

theorem pickZetaB_one : pickZetaB 1 = 1 / 4 := by
  simp [pickZetaB]

set_option maxRecDepth 8192 in
theorem pickZetaB_even_seeds :
    pickZetaB 2 = (Real.pi : ℂ)^2 / 96 ∧
    pickZetaB 4 = (Real.pi : ℂ)^4 / 1920 := by
  have hb2 : bernoulli 2 = 1 / 6 := by decide +kernel
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hz2 := riemannZeta_two_mul_nat (k := 1) (by decide)
  have hz4 := riemannZeta_two_mul_nat (k := 2) (by decide)
  norm_num [hb2, hb4, Nat.factorial] at hz2 hz4
  constructor <;> norm_num [pickZetaB, hz2, hz4] <;> ring

theorem pickZetaB_zero_free_iff :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → pickZetaB s ≠ 0 := by
  constructor
  · intro hp s hs
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hz : riemannZeta s ≠ 0 := by
      by_cases ht : s.re < 1
      · exact P_iff_right_half_strip.mp hp s hs ht
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt ht)
    rw [pickZetaB, if_neg h1]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hz)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  · intro h
    apply P_iff_right_half_strip.mpr
    intro s hs ht hz
    have h1 : s ≠ 1 := by rintro rfl; norm_num at ht
    exact h s hs (by simp [pickZetaB, h1, hz])

theorem pickZetaB_bound_of_floor_integral {s J : ℂ} (hs : 1 / 2 < s.re)
    (hrep : s ≠ 1 → riemannZeta s = s / (s - 1) - s * J)
    (hJ : ‖J‖ ≤ 1 / s.re) : ‖pickZetaB s‖ < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hform : pickZetaB s = (1 - (s - 1) * J) / (4 * s) := by
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    · rw [pickZetaB, if_neg h1, hrep h1]
      field_simp [hs0, sub_ne_zero.mpr h1] <;> ring
  have hd : ‖s - 1‖ ≤ ‖s‖ := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg s) h.le 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hsq
    nlinarith
  have hj : ‖J‖ < 2 :=
    hJ.trans_lt ((div_lt_iff₀ (show 0 < s.re by linarith)).2 (by linarith))
  have hn := norm_pos_iff.mpr hs0
  have hnum := norm_sub_le (1 : ℂ) ((s - 1) * J)
  rw [norm_one, norm_mul] at hnum
  rw [hform, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
    div_lt_iff₀ (by positivity)]
  linarith only [hnum, mul_le_mul_of_nonneg_right hd (norm_nonneg J),
    mul_lt_mul_of_pos_left hj hn, Complex.re_le_norm s, hs]

noncomputable def pickEvenFactor (s : ℂ) (j : ℕ) : ℂ :=
  (s - (↑(2 * (j : ℝ)) : ℂ)) / (s - 1 + (↑(2 * (j : ℝ)) : ℂ))

theorem pick_even_factor_decay {s : ℂ} (hs : 1 / 2 < s.re) {j : ℕ}
    (hj : 1 ≤ j) (hsize : ‖s - 1‖ ≤ (j : ℝ)) :
    ‖pickEvenFactor s j‖ ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (j : ℝ) - Real.log ((j : ℝ) + 1))) := by
  let x : ℝ := 2 * (j : ℝ)
  let d : ℂ := s - 1 + (x : ℂ)
  let r : ℝ := ‖pickEvenFactor s j‖
  let a : ℝ := (2 * s.re - 1) / 6
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hdre : 0 < d.re := by
    simp only [d, x, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hd := hdre.trans_le (Complex.re_le_norm d)
  have hid : (1 - r ^ 2) * ‖d‖ ^ 2 = (2 * s.re - 1) * (2 * x - 1) := by
    change (1 - ‖(s - (x : ℂ)) / d‖ ^ 2) * ‖d‖ ^ 2 = _
    rw [norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hgap : 0 ≤ 1 - r ^ 2 := by
    have hp : 0 < (2 * s.re - 1) * (2 * x - 1) :=
      mul_pos (by linarith) (by dsimp [x]; linarith)
    by_contra! hn
    linarith only [hid, hp, mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg ‖d‖)]
  have hden : ‖d‖ ≤ 3 * (j : ℝ) := calc
    ‖d‖ ≤ ‖s - 1‖ + ‖(x : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 * (j : ℝ) := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      dsimp only [x]
      linarith
  have hhi := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg d) hden 2) hgap
  have hlo : (2 * s.re - 1) * (3 * (j : ℝ)) ≤ (2 * s.re - 1) * (2 * x - 1) :=
    mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) (by linarith)
  have hq : 2 * s.re - 1 ≤ (1 - r ^ 2) * (3 * (j : ℝ)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 3 * (j : ℝ) by positivity)).mp
    nlinarith only [hid, hhi, hlo]
  have hr : r ≤ 1 - a / (j : ℝ) := by
    have h := (div_le_iff₀ hj0).2
      (show a ≤ (1 - r ^ 2) / 2 * (j : ℝ) by dsimp only [a]; linarith only [hq])
    nlinarith only [h, sq_nonneg (1 - r)]
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hj1 hj0)
  rw [Real.log_div hj1.ne' hj0.ne',
    show ((j : ℝ) + 1) / (j : ℝ) - 1 = 1 / (j : ℝ) by field_simp [hj0.ne'] <;> ring] at hl
  change r ≤ Real.exp (a * _)
  calc
    r ≤ 1 - a / (j : ℝ) := hr
    _ ≤ Real.exp (-(a / (j : ℝ))) := by
      linarith only [Real.add_one_le_exp (-(a / (j : ℝ)))]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        -(a / (j : ℝ)) = -(a * (1 / (j : ℝ))) := by simp only [div_eq_mul_inv, one_mul]
        _ ≤ -(a * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hl ha.le)
        _ = _ := by ring

theorem pick_even_product_decay {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) (n : ℕ) :
    (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (J : ℝ) - Real.log ((J : ℝ) + (n : ℝ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hn : (J : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J n
    have hf := pick_even_factor_decay hs (j := J + n) (by omega) (hsize.trans hn)
    refine (mul_le_mul ih hf (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    push_cast
    congr 1 <;> ring_nf

theorem pick_even_product_eventually_small {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) < ε := by
  let a : ℝ := (2 * s.re - 1) / 6
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.log (J : ℝ) - Real.log ε / a))
  refine ⟨N, fun n hn => (pick_even_product_decay hs hJ hsize n).trans_lt ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : Real.exp (Real.log (J : ℝ) - Real.log ε / a) < (J : ℝ) + (n : ℝ) := by
    linarith only [hN, hNn, Nat.cast_nonneg (α := ℝ) J]
  have hlog := Real.log_lt_log (Real.exp_pos _) hbig
  rw [Real.log_exp] at hlog
  change Real.exp (a * _) < ε
  calc
    _ < Real.exp (Real.log ε) := by
      apply Real.exp_lt_exp.mpr
      calc
        _ < a * (Real.log ε / a) := mul_lt_mul_of_pos_left (by linarith only [hlog]) ha
        _ = _ := by field_simp [ha.ne']
    _ = ε := Real.exp_log hε
```
