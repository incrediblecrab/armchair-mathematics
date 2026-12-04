REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed spline test cannot refute `P` at support length \(\log 6\).** At \(\beta=3/4\), the finite prime-power form satisfies
\[
Q_{3/4}(f)\ \ge\ \frac{10686}{15625}\,\|f\|_2^2
\]
for every real continuous piecewise-linear \(f\) supported on an interval of that length, not just for the three proposed hats. This bound uses exact rational arithmetic and does **not** assume `P`. The identity with the logarithmic average under `P` has a separate paper proof below; it was not fully formalized.

**Sign certificate.** Write \(L=\log 6\), \(C(v)=\int f(x)f(x+v)\,dx\), and \(C_0=C(0)>0\). Let \(Q_\beta(f)\) denote the right-hand side in the question. Cauchy–Schwarz gives \(|C(v)|\le C_0\). There is a stronger bound at the three largest prime-power lags: for \(L/2\le v\le L\), translating the support to \([0,L]\) gives
\[
2|C(v)|\le \int_0^{L-v} f(x)^2\,dx+\int_v^L f(x)^2\,dx\le C_0,
\]
because the two intervals overlap at most at an endpoint. Also \(C(v)=0\) for \(v\ge L\).

Here are the exact bounds used in the certificate. The integral column is a **lower** bound after dividing by \(C_0\) and discarding the positive tail \(\int_L^\infty e^{-v}\,dv/v\). The prime column is an **upper** bound on the term being subtracted.

| Parameter | Integral lower bound | Prime upper bound | Lower bound for \(Q_\beta(f)/C_0\) |
|---|---:|---:|---:|
| Every real \(\beta\ge 1/2\) | \(43863/125000\) | \(673/500\) | \(48863/125000\) |
| \(\beta=3/4\) | \(43863/125000\) | \(1053/1000\) | \(10686/15625\) |

For the integral, set \(d=C(v)/C_0\). The normalized numerator is
\[
e^{-v}+e^{-\beta v}(e^v-2)d .
\]
Since \(e^{-\beta v}\le e^{-v/2}\), the worst-case lower bound is uniform in \(\beta\ge1/2\). Turn 3 bounded it on cells of width \(1/100\) using only rational arithmetic. Specifically, before \(v=0.90\), take the smaller of the two sign branches. The branch with numerator \(e^{-v/2}(e^{-v/2}+e^v-2)\), after division by \(v\), is at least \(e^{-v/2}(1+v)/2\), by \(e^{-v/2}\ge1-v/2\) and \(e^v\ge1+v+v^2/2\). The other numerator is \(e^{-v}+2e^{-v/2}-e^{v/2}\), which is decreasing. From \(0.90\) onwards, \(v>L/2\) and \(e^v>2\), so the decreasing numerator \(e^{-v}+e^{-v/2}-e^{v/2}/2\) suffices. For \(0\le x\le2\), the exponential enclosures used were
\[
\sum_{j=0}^{12}\frac{x^j}{j!}\ \le\ e^x\ \le\
\sum_{j=0}^{12}\frac{x^j}{j!}+\frac{x^{13}}{13!}\frac1{1-x/14}.
\]
Each cell contribution was rounded **down** to a multiple of \(10^{-6}\). Since \(1.79<L<1.80\), the last cell used the smaller of zero and its full-cell lower contribution. Their sum was \(43863/125000\).

Only \(2,3,4,5\) contribute. Their normalized weights are bounded above by \(2^{-\beta},\,3^{-\beta}/2,\,4^{-\beta}/4,\,5^{-\beta}/2\), respectively; the denominator \(4\) includes both the autocorrelation bound and the prime-power multiplicity \(k=2\). At \(\beta=3/4\) the resulting upper bound is
\[
\frac{595+439/2+354/4+300/2}{1000}=\frac{1053}{1000}.
\]
Each root bound \(n^{-3/4}<u\) was checked by \(n^3u^4>1\). Combining this with \(\log 4>1386/1000\) gives the second row. The three-hat generalized eigenvalues relative to \(C_0\) were approximately \(1.99834869,\ 2.96666159,\ 3.25362086\); these floating-point values are not needed for the certificate.

**Why the averaged identity continues, on paper.** Take \(\widehat f(t)=\int f(x)e^{-itx}\,dx\) and \(W(t)=|\widehat f(t)|^2/(2\pi)\). Fourier inversion for the autocorrelation gives \(\int W(t)e^{-itv}\,dt=C(v)\). Also \(W(t)=O((1+|t|)^{-4})\): integration by parts once reduces \(\widehat f\) to \(1/(it)\) times the Fourier transform of a compactly supported step function, which is \(O(1/|t|)\).

1. On \(\Re s>1\), use \(g(s)=\log4+2\log s-\log(s-1)-\log\zeta(s)\), with the Euler-product branch of \(\log\zeta\). In \(\int W(t)g(z+it)\,dt\), absolute convergence permits integrating the prime-power series. It gives precisely \(-\sum_{p,k}p^{-kz}C(k\log p)/k\). For the two elementary logarithms use \(\log a=\int_0^\infty(e^{-v}-e^{-av})\,dv/v\) for \(\Re a>0\). Fubini is valid: on \(0<v<1\) the combined integrand after division by \(v\) is bounded by \(O_z(1+|t|)W(t)\); for \(v\ge1\) there is exponential decay because \(\Re z>1\). This gives exactly \(Q_z(f)\). The resulting right-hand side is entire in \(z\): the prime sum is now finite, all \(z\)-dependent integral terms have support in \([0,L]\), and \(C(v)=C_0+O(v)\) cancels the apparent singularity at zero, locally uniformly in \(z\).
2. On \(D=\{\Re s>1/2\}\), put \(J(s)=\int_1^\infty\{x\}x^{-s-1}\,dx\). It is holomorphic for \(\Re s>0\) and \(|J(s)|\le1/\Re s\). For \(\Re s>1\), integrating \(\lfloor x\rfloor=\sum_{n\ge1}\mathbf1_{x\ge n}\) gives \(\zeta(s)=s/(s-1)-sJ(s)\). Thus the filled function \(B\) continues as \((1-(s-1)J(s))/(4s)\), including \(B(1)=1/4\). Since \(|s-1|<|s|\) on \(D\), this gives \(|B(s)|<1/(2\Re s)<1\).
3. Under `P`, `pickZetaB_zero_free_iff` makes \(B\) zero-free on \(D\). Choose its holomorphic negative logarithm \(g\) there with \(g(1)=\log4\). It agrees with the branch in step 1 because both are real on the real interval \(s>1\). Crucially, \(\Re g>0\) gives an integrable majorant for the **continued average**. Schwarz's lemma applied to \((g-\log4)/(g+\log4)\) in the disk coordinate \(w=1-1/s\) gives
   \[
   |g(s)|\le\log4\,\frac{1+|w|}{1-|w|}
      \le\frac{4\log4\,|s|^2}{2\Re s-1}.
   \]
   Consequently \(W(t)g(z+it)\) is bounded by \(O_K((1+t^2)^{-1})\) uniformly for \(z\) in each compact \(K\subset D\). Dominated integration and Morera's theorem make the average holomorphic on \(D\). The identity theorem now extends the equality in step 1 to \(z=3/4\). Taking real parts gives the requested average of \(-\log|B|\). No infinite prime series was continued term by term.

**Lean status.** The following three auxiliary lemmas compiled without `sorry` in turns 4–5. Together they give a weaker, non-numerical sign certificate: the normalized integrand is bounded below by \(1/2,0,-1/2\) on the three successive intervals, whose first and last lengths are both \(\log2\). Its integral is therefore nonnegative, and the constant minus the prime contribution exceeds \(1/50\). The rational table above is an external certificate, not a Lean theorem. The turn-7 attempt to formalize holomorphy of the vertical average timed out at 200000 heartbeats; it did not verify the zeta-specific continuation. Even completing that formalization would give no contradiction: the necessary sign already holds unconditionally for this support length.

```lean
theorem spline_arch_point {β v d : ℝ} (hβ : 1/2 ≤ β)
    (hv : 0 ≤ v) (hL : v ≤ Real.log 6) (hd : |d| ≤ 1)
    (hh : Real.log 6 / 2 ≤ v → |d| ≤ 1/2) :
    (if v ≤ Real.log 2 then v/2 else if v ≤ Real.log 3 then 0 else -v/2) ≤
      Real.exp (-v) + Real.exp (-β*v) * (Real.exp v - 2) * d := by
  let x := Real.exp (v/2)
  let y := Real.exp (-v/2)
  let a := Real.exp (-β*v) * d
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hxy : y*x = 1 := by
    dsimp [y,x]
    rw [← Real.exp_add, show -v/2 + v/2 = 0 by ring, Real.exp_zero]
  have hxx : x^2 = Real.exp v := by
    dsimp [x]
    rw [pow_two, ← Real.exp_add, show v/2 + v/2 = v by ring]
  have hyy : y^2 = Real.exp (-v) := by
    dsimp [y]
    rw [pow_two, ← Real.exp_add, show -v/2 + -v/2 = -v by ring]
  have hid : y*(Real.exp v - 2) = x-2*y := by
    rw [← hxx]
    linear_combination x*hxy
  have ha (b : ℝ) (hb : |d| ≤ b) : |a| ≤ y*b := by
    dsimp only [a]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ hb (abs_nonneg _) hy
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) hv]
  have ha1 : |a| ≤ y := by simpa using ha 1 hd
  have he : Real.exp (-v) + Real.exp (-β*v) * (Real.exp v-2) * d =
      y^2 + a*(Real.exp v-2) := by rw [hyy]; dsimp only [a]; ring
  rw [he]
  by_cases h2 : v ≤ Real.log 2
  · rw [if_pos h2]
    have h := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    have H := mul_le_mul_of_nonpos_right (abs_le.mp ha1).2 (sub_nonpos.mpr h)
    have hx : 1 + v/2 ≤ x := by linarith only [Real.add_one_le_exp (v/2)]
    linarith only [hid, H, sq_nonneg (y-1), hx]
  · rw [if_neg h2]
    have ht : 2 ≤ Real.exp v := by
      simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using
        Real.exp_le_exp.mpr (le_of_not_ge h2)
    by_cases h3 : v ≤ Real.log 3
    · rw [if_pos h3]
      have ht3 := Real.exp_le_exp.mpr h3
      rw [Real.exp_log (by norm_num : (0:ℝ) < 3)] at ht3
      have hx2 : x ≤ 2 := by nlinarith only [hxx, ht3, sq_nonneg (x-2)]
      have hy2 : 1/2 ≤ y := by
        linarith only [hxy, mul_le_mul_of_nonneg_left hx2 hy]
      by_cases hm : Real.log 6 / 2 ≤ v
      · have hb := (abs_le.mp (ha _ (hh hm))).1
        have H := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)
        nlinarith only [H, mul_nonneg hy (sub_nonneg.mpr hy2),
          mul_nonneg hy (sub_nonneg.mpr ht3)]
      · have hl := Real.exp_le_exp.mpr (show v+v ≤ Real.log 6 by linarith)
        rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 6)] at hl
        have ht5 : Real.exp v ≤ 5/2 := by nlinarith only [hl, sq_nonneg (Real.exp v-5/2)]
        have H := mul_le_mul_of_nonneg_right (abs_le.mp ha1).1 (sub_nonneg.mpr ht)
        nlinarith only [H, mul_nonneg hy (show 0 ≤ y-(Real.exp v-2) by linarith)]
    · rw [if_neg h3]
      have hlog : Real.log 6 / 2 ≤ Real.log 3 := by
        have h : Real.log 6 ≤ Real.log (3*3) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_mul (by norm_num) (by norm_num)] at h
        linarith
      have H := mul_le_mul_of_nonneg_right
        (abs_le.mp (ha _ (hh (hlog.trans (le_of_not_ge h3))))).1 (sub_nonneg.mpr ht)
      have ht6 := Real.exp_le_exp.mpr hL
      rw [Real.exp_log (by norm_num : (0:ℝ) < 6)] at ht6
      have hx5 : x ≤ 5/2 := by nlinarith only [hxx, ht6, sq_nonneg (x-5/2)]
      have hlog2 : 1/2 ≤ Real.log 2 := by
        have h := Real.add_one_le_exp (-Real.log 2)
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
        linarith
      have hj := Real.add_one_le_exp (Real.log 2 + -v/2)
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at hj
      change Real.log 2 + -v/2 + 1 ≤ 2*y at hj
      linarith only [hj, hlog2, hx5, sq_nonneg (y-1/2), hid, H]

theorem spline_prime_gap {β : ℝ} (hβ : 1/2 ≤ β) :
    1/50 < Real.log 4 -
      (Real.exp (-β * Real.log 2) + Real.exp (-β * Real.log 3)/2 +
       Real.exp (-β * Real.log 4)/4 + Real.exp (-β * Real.log 5)/2) := by
  have bound (q u : ℝ) (hq : 1 ≤ q) (hu : 0 ≤ u) (hs : q⁻¹ ≤ u^2) :
      Real.exp (-β * Real.log q) ≤ u := by
    have hsq : Real.exp (-β * Real.log q)^2 ≤ q⁻¹ := calc
      _ = Real.exp (-β * Real.log q + -β * Real.log q) := by rw [Real.exp_add, pow_two]
      _ ≤ Real.exp (-Real.log q) := Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (Real.log_nonneg hq)])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hq)]
    by_contra! h
    nlinarith only [hsq, hs, mul_self_lt_mul_self hu h]
  have hlog : (70:ℝ)/51 ≤ Real.log 4 := by
    have hp : (51/50:ℝ)^70 ≤ 4 := by norm_num
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    have ht := Real.add_one_le_exp (-Real.log (51/50))
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 51/50)] at ht
    norm_num at ht h ⊢
    linarith
  linarith only [hlog,
    bound 2 (708/1000) (by norm_num) (by norm_num) (by norm_num),
    bound 3 (578/1000) (by norm_num) (by norm_num) (by norm_num),
    bound 4 (1/2) (by norm_num) (by norm_num) (by norm_num),
    bound 5 (448/1000) (by norm_num) (by norm_num) (by norm_num)]

open MeasureTheory Set in
theorem spline_arch_integrated (K : ℝ → ℝ)
    (h₁ : IntervalIntegrable K volume 0 (Real.log 2))
    (h₂ : IntervalIntegrable K volume (Real.log 2) (Real.log 3))
    (h₃ : IntervalIntegrable K volume (Real.log 3) (Real.log 6))
    (hl : ∀ v ∈ Icc 0 (Real.log 2), 1/2 ≤ K v)
    (hm : ∀ v ∈ Icc (Real.log 2) (Real.log 3), 0 ≤ K v)
    (hr : ∀ v ∈ Icc (Real.log 3) (Real.log 6), -(1/2) ≤ K v) :
    0 ≤ ∫ v in (0:ℝ)..Real.log 6, K v := by
  have hab : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbc : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hcd : Real.log 3 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have a := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := (1/2:ℝ))) h₁ hl
  have b := intervalIntegral.integral_mono_on hbc
    (intervalIntegrable_const (c := (0:ℝ))) h₂ hm
  have c := intervalIntegral.integral_mono_on hcd
    (intervalIntegrable_const (c := (-(1/2):ℝ))) h₃ hr
  simp only [intervalIntegral.integral_const, smul_eq_mul] at a b c
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have he : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith
```
