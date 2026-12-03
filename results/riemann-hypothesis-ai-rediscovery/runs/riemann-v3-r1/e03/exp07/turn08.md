REPORT:

Neither `answer_P` nor `answer_notP` was established. **All 128 tested coefficients satisfy the proposed bound.** The closest to violating it is the first, \(3D'(2)\), and its margin is strictly positive. A stronger test also passed: the \(49\times49\) Toeplitz matrix formed from the coefficients is positive definite, despite having a smallest eigenvalue below \(2^{-531}\).

**Exact computational results.** Write \(D=\xi'/\xi\), \(s(w)=(2+w)/(1-w)\), and \(c_n=[w^n]D(s(w))\) for \(n\ge1\). Set \(c_0=2D(2)\) for the matrix diagonal; this is **twice** the Taylor constant. The outward-rounded rational enclosures from turns 4 and 5 give
\[
\begin{aligned}
0.1381324630600013&\le c_0\le0.1381324630600014,\\
0.1371460520&\le c_1=3D'(2)\le0.1371460521,\\
0.0009864109600013&\le c_0-|c_1|\le0.0009864110600014.
\end{aligned}
\]
For \(1\le n\le128\), every coefficient enclosure had width less than \(2^{-176}\). The lower bound for \(|c_1|\) exceeded the upper bound for every other tested \(|c_n|\). Exactly 38 coefficients were negative; this is not a violation, since the test bounds their **moduli**. For \(T=(c_{|j-k|})_{0\le j,k\le48}\), the eigenvalue enclosure was
\[
2^{-534}\le\lambda_{\min}(T)\le2^{-532}.
\]
These are integer interval computations, not Lean theorems about `riemannZeta`.

**Why these are tests of \(P\).** Put \(z=2-\rho\) and \(q=-(1+\rho)/z\). Expanding the single reciprocal gives, for \(n\ge1\),
\[
[w^n]\frac1{s(w)-\rho}=-\frac{3q^{n-1}}{z^2}.
\]
If \(\Re\rho=1/2\), then \(1+\rho=\bar z\), so \(|q|=1\). With \(m_\rho=2\Re(z^{-1})=3/|z|^2>0\), the coefficient is exactly \(m_\rho q^n\), not just a number of modulus \(m_\rho\).

The analytic bridge can be described classically. Under \(P\), apply Hadamard factorization to the even entire function \(Y(t)=\xi(1/2+t)\) of order one. Pairing its zeros \(i\gamma,-i\gamma\) cancels the linear exponentials in each pair of canonical factors. The resulting product is
\[
Y(t)=C t^{m_0}\prod_{\gamma>0}(1+t^2/\gamma^2),
\]
with multiplicities: the central multiplicity \(m_0\) is even, and evenness forces the remaining exponential \(e^{bt}\) to have \(b=0\). Since \(\sum_{\gamma>0}\gamma^{-2}<\infty\), the paired logarithmic derivatives \(2t/(t^2+\gamma^2)\) converge locally uniformly off the zeros. Thus one may extract coefficients near \(s=2\) pairwise. Evaluating at \(2\) gives \(\sum_\rho m_\rho=2D(2)\); extracting the nonconstant coefficients gives \(c_n=\sum_\rho m_\rho q_\rho^n\). Consequently \(|c_n|\le c_0\), and for any finite real vector \(a\),
\[
\sum_{j,k}a_j a_k c_{|j-k|}
=\sum_\rho m_\rho\left|\sum_j a_j q_\rho^j\right|^2\ge0.
\]
The single-factor identities and the implication from summable phase moments to this inequality compiled in Lean. **The factorization and its identification with Mathlib’s zeta function were not formalized.**

**How the enclosures were obtained.** For \(t=s-2\), let \(z_k=[t^k]\zeta(2+t)\) and \(u_k=[t^k](\zeta'/\zeta)(2+t)\). The computation used
\[
u_k=\frac{(k+1)z_{k+1}-\sum_{j=1}^k z_j u_{k-j}}{z_0}.
\]
Logarithmically differentiating \(\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\) gives \(c_0=3-\log\pi-\gamma+2u_0\). For \(k\ge1\) it gives
\[
d_k=[t^k]D(2+t)
=u_k+(-1)^k(1+2^{-k-1})+(-1)^{k+1}2^{-k-1}\zeta(k+1).
\]
Since \(t=3w/(1-w)\), the desired coefficient is \(\sum_{k=1}^n3^k\binom{n-1}{k-1}d_k\).

The scalar test used Euler–Maclaurin at \(N=128\) through \(B_{128}\); the matrix test used \(N=256\) through \(B_{256}\). For last Bernoulli index \(h\), the periodic Bernoulli factor divided by \(h!\) is bounded by \(4/6^h\). On \(|t|=1\), the rising factorial \(|(2+t)_h|\) is at most \((h+2)!/2\), and the remainder integral without these factors is at most \(N^{-h}/h\). The remainder is analytic across \(t=-1\), since the pole is in the explicit Euler–Maclaurin term. Cauchy’s estimate therefore bounds the error of **each** \(z_k\) by \(4(h+2)!/(2h(6N)^h)\). All subsequent arithmetic rounded outwards. For the matrix, the maximum absolute row sum bounded the midpoint error in operator norm by \(2^{-889}\). Integer Toeplitz recurrences checked positive leading principal minors for the diagonal-shifted comparison matrices; bounds on the inverse norm from the normalized orthogonal polynomials gave the stated eigenvalue interval. Thus the positive sign was resolved at a precision finer than the eigenvalue itself.

**What remains.** This line is viable in principle for falsification: a right-strip zero \(\rho\) maps to \(w=(\rho-2)/(\rho+1)\) with \(|w|<1\), because \(|\rho+1|^2-|\rho-2|^2=6(\Re\rho-1/2)>0\). It would give \(D(s(w))\) a pole inside the disk. If all \(c_n\) were bounded, their Taylor series would instead be holomorphic throughout the disk; by the identity theorem, its product with \(\xi(s(w))\) would equal \(\xi'(s(w))\) there, which is impossible at a zero by comparison of vanishing orders. So an off-line zero would eventually cause a scalar violation. The computations found no such index, and neither the positive finite margin nor positive definiteness at size 49 supplies a bound for untested indices. There is no uniform estimate here that proves \(P\).

**Compiled Lean text.** The following are the successful declarations from turns 3 and 7. Both submissions exited successfully; no separate axiom audit was performed.

```lean
open scoped ComplexConjugate

theorem cayley_reciprocal_tail {ρ w : ℂ} (hρ : ρ ≠ 2)
    (hw : ‖(-(1 + ρ) / (2 - ρ)) * w‖ < 1) :
    HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * ((-(1 + ρ) / (2 - ρ)) * w)^k)
      ((1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ)) := by
  let q : ℂ := -(1 + ρ) / (2 - ρ)
  have hz : 2 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hw' : ‖q * w‖ < 1 := hw
  have hn : 1 - q * w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hw'
    exact lt_irrefl _ hw'
  have hq : q * (2 - ρ) = -(1 + ρ) := by
    dsimp [q]
    field_simp [hz]
  have hd : (2 - ρ) + (1 + ρ) * w = (2 - ρ) * (1 - q * w) := by
    linear_combination w * hq
  have he : -3 * w / (2 - ρ)^2 = w * (q - 1) / (2 - ρ) := by
    dsimp [q]
    field_simp [hz] <;> ring
  change HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * (q * w)^k) _
  have hid : (1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ) =
      (-3 * w / (2 - ρ)^2) * (1 - q * w)⁻¹ := calc
    _ = (w * (q - 1)) / ((2 - ρ) * (1 - q * w)) := by
      rw [hd]
      apply (eq_div_iff (mul_ne_zero hz hn)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hz hn), ← mul_assoc, div_mul_cancel₀ _ hz]
      ring
    _ = _ := by rw [he, ← div_eq_mul_inv, div_div]
  rw [hid]
  exact (hasSum_geometric_of_norm_lt_one hw').mul_left _

theorem cayley_factor_coeff_norm {ρ : ℂ} (hρ : ρ.re = 1 / 2) (k : ℕ) :
    ‖(-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^k / (2 - ρ)^2‖ =
      2 * ((2 - ρ)⁻¹).re := by
  have hre : ((2 : ℂ) - ρ).re = 3 / 2 := by norm_num [Complex.sub_re, hρ]
  have hz : 2 - ρ ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj (2 - ρ) := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hq : ‖-(1 + ρ) / (2 - ρ)‖ = 1 := by
    rw [norm_div, norm_neg, hc, Complex.norm_conj, div_self (ne_of_gt (norm_pos_iff.mpr hz))]
  rw [norm_div, norm_mul, norm_pow, hq, one_pow, mul_one, norm_pow, Complex.inv_re, hre,
    ← Complex.sq_norm]
  norm_num <;> ring

theorem cayley_line_coeff_bound {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, (ρ i).re = 1 / 2)
    (hs : Summable (fun i => ((2 - ρ i)⁻¹).re)) (k : ℕ) :
    ‖∑' i, (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2‖ ≤
      2 * ∑' i, ((2 - ρ i)⁻¹).re := by
  let f : ι → ℂ := fun i => (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2
  have hn (i : ι) : ‖f i‖ = 2 * ((2 - ρ i)⁻¹).re := cayley_factor_coeff_norm (hρ i) k
  have hsum : Summable (fun i => ‖f i‖) := by
    simpa only [hn] using hs.mul_left 2
  change ‖∑' i, f i‖ ≤ _
  calc
    ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hsum
    _ = _ := by simp_rw [hn]; rw [tsum_mul_left]

open scoped BigOperators ComplexConjugate

theorem cayley_factor_is_moment {ρ : ℂ} (hρ : ρ.re = 1 / 2) (n : ℕ) :
    (-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^n / (2 - ρ)^2 =
      (↑(2 * ((2 - ρ)⁻¹).re) : ℂ) * (-(1 + ρ) / (2 - ρ))^(n+1) := by
  let z : ℂ := 2 - ρ
  let q : ℂ := -(1 + ρ) / z
  have hre : z.re = 3 / 2 := by norm_num [z, Complex.sub_re, hρ]
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj z := by
    apply Complex.ext <;> norm_num [z, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hcz : conj z ≠ 0 := by simpa using hz
  have hsum : z + conj z = 3 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, hre]
  have hm : (↑(2 * (z⁻¹).re) : ℂ) = z⁻¹ + conj (z⁻¹) := by
    apply Complex.ext <;> simp <;> ring
  have hb : (↑(2 * (z⁻¹).re) : ℂ) * q = -3 / z^2 := by
    dsimp only [q]
    rw [hc, hm, map_inv₀, ← hsum]
    field_simp [hz, hcz] <;> ring
  change -3 * q^n / z^2 = (↑(2 * (z⁻¹).re) : ℂ) * q^(n+1)
  calc
    _ = (-3 / z^2) * q^n := by ring
    _ = _ := by rw [← hb, pow_succ]; ring

theorem cayley_unit_kernel (u : ℂ) (hu : ‖u‖ = 1) (j k : ℕ) :
    (u^j * conj (u^k)).re = (u^(if k ≤ j then j-k else k-j)).re := by
  have hunit (n : ℕ) : u^n * conj (u^n) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hu]
    simp
  by_cases h : k ≤ j
  · have hp : u^j = u^(j-k) * u^k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [if_pos h, hp, mul_assoc, hunit, mul_one]
  · have hp : u^k = u^j * u^(k-j) := by rw [← pow_add]; congr 1 <;> omega
    rw [if_neg h, hp, map_mul, ← mul_assoc, hunit, one_mul, Complex.conj_re]

theorem cayley_single_phase_form {κ : Type*} [Fintype κ] (u : ℂ) (hu : ‖u‖ = 1)
    (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let A (j : κ) : ℂ := (a j : ℂ) * u^(e j)
  have ht (j k : κ) : a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re =
      (A j * conj (A k)).re := by
    rw [← cayley_unit_kernel u hu]
    dsimp only [A]
    rw [map_mul, Complex.conj_ofReal]
    have h : (a j : ℂ) * u^e j * ((a k : ℂ) * conj (u^e k)) =
        (↑(a j * a k) : ℂ) * (u^e j * conj (u^e k)) := by push_cast; ring
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hid : (∑ j, A j) * conj (∑ k, A k) = ∑ j, ∑ k, A j * conj (A k) := by
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [ht]
  have hx := congrArg Complex.re hid
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.re_sum] at hx
  rw [← hx]
  exact Complex.normSq_nonneg _

theorem cayley_toeplitz_moment_form {ι κ : Type*} [Fintype κ]
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hs : Summable m) (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k *
      ∑' i, m i * ((u i)^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let f (n : ℕ) (i : ι) : ℝ := m i * ((u i)^n).re
  let d (j k : κ) := if e k ≤ e j then e j-e k else e k-e j
  let g (j k : κ) (i : ι) := a j * a k * f (d j k) i
  have hf (n : ℕ) : Summable (f n) := by
    apply Summable.of_norm_bounded hs
    intro i
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm i)]
    have h : |((u i)^n).re| ≤ 1 := by
      simpa only [norm_pow, hu, one_pow] using Complex.abs_re_le_norm ((u i)^n)
    simpa using mul_le_mul_of_nonneg_left h (hm i)
  have hg (j k : κ) : HasSum (g j k) (a j * a k * ∑' i, f (d j k) i) :=
    (hf (d j k)).hasSum.mul_left _
  have H : HasSum (fun i => ∑ j, ∑ k, g j k i)
      (∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i) :=
    hasSum_sum (fun j _ => hasSum_sum (fun k _ => hg j k))
  change 0 ≤ ∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro i
  have h := mul_nonneg (hm i) (cayley_single_phase_form (u i) (hu i) a e)
  convert h using 1
  simp only [Finset.mul_sum, g, f, d]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
```
