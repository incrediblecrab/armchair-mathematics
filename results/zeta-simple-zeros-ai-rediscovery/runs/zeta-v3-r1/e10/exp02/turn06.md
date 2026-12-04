REPORT:

**The strongest unconditional Lean bound established is \(\kappa=0\).** With the definitions unchanged, the template replacement is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The checker reported exactly `propext`, `Classical.choice`, and `Quot.sound` for `Problem.answer`. This proves the inequality at every height, since \((0-\varepsilon)N(T)\le 0\le N_0^*(T)\). It does not show that zero is optimal.

**Band-limited moment: what Lean established.** Turn 1 compiled the logarithmic frequency separation and disjointness of the half-open cells. Turn 2’s `BandPlancherel.packet_energy` proof elaborated before the later search commands failed: for disjoint cells \(B_j=[v_j,v_j+h)\),
\[
\int_{\mathbb R}\left|\sum_j a_j1_{B_j}(x)\right|^2\,dx=h\sum_j|a_j|^2.
\]
The attempted Plancherel proof stopped at agreement of the ordinary and \(L^2\) Fourier transforms. The direct calculation in Turn 5 bypassed that issue. For `kernel q t := (1 - Real.cos (q*t)) / t^2`, its checked cosine-transform proof was:

```lean
theorem cos_transform (q d : ℝ) :
    (∫ t : ℝ, kernel q t * Real.cos (d*t)) =
      (|d+q| + |d-q| - 2*|d|)/2 * ∫ t : ℝ, kernel 1 t := by
  have hp : Integrable (fun t => kernel (d+q) t + kernel (d-q) t) :=
    (kernel_integrable _).add (kernel_integrable _)
  have hm : Integrable (fun t => 2 * kernel d t) := (kernel_integrable _).const_mul _
  calc
    _ = ∫ t : ℝ, (1/2 : ℝ) * ((kernel (d+q) t + kernel (d-q) t) - 2*kernel d t) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [kernel, add_mul, sub_mul, Real.cos_add, Real.cos_sub, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub hp hm,
        integral_add (kernel_integrable (d+q)) (kernel_integrable (d-q)), integral_const_mul,
        kernel_mass (d+q), kernel_mass (d-q), kernel_mass d]
      ring
```

For the exact reusable Lean source, the successful pieces are Turn 1’s `BandMoment` block, Turn 2’s `packet_energy` through its final `simp` (omit the `#find` commands), and Turn 5 from `def kernel` through `integrable_kernel_cos`, plus `quadrature_expand`. In particular, `cos_transform_zero` includes the support **boundary** \(|d|=q\), and `sin_transform` vanishes for every \(d\).

**The translated polynomial identity and an explicit window bound follow on paper.** Take \(X\ge1\), \(q=1/X\), \(k_q(t)=(1-\cos(qt))/t^2\), and \(P(t)=\sum_{1\le n\le X}a_ne^{-it\log n}\). For \(m<n\le X\), applying \(\log y\le y-1\) at \(y=m/n\) gives
\[
\log n-\log m\ge (n-m)/n\ge q.
\]
After substituting \(s=t-u\), the \((m,n)\) term in the integrated expansion of \(|P(t)|^2\) is
\[
a_m\overline{a_n}\,e^{-iu d}\int_{\mathbb R}k_q(s)e^{-isd}\,ds,
\qquad d=\log m-\log n.
\]
Each term is absolutely integrable. For \(m\ne n\), the real part of the integral vanishes by `cos_transform_zero` and the imaginary part by `sin_transform`. For \(m=n\) the integral is the mass of \(k_q\). Thus every translate gives exactly the diagonal, for arbitrary complex coefficients.

The mass is \(\pi q\): scaling reduces this to \(q=1\), and Tonelli applied to the nonnegative integrand \(r e^{-rt}(1-\cos t)\) gives
\[
\int_{\mathbb R} k_1(t)\,dt
=2\int_0^\infty r\left(\frac1r-\frac{r}{r^2+1}\right)dr
=2\int_0^\infty\frac{dr}{1+r^2}=\pi.
\]
Here \(\int_0^\infty r e^{-rt}\,dr=1/t^2\) for \(t>0\). The requested sinc-squared weight equals \(2X^2k_q\) almost everywhere, so its diagonal multiplier is \(2\pi X\).

In particular, for \(T>0\) and \(H>4X/\pi\),
\[
\boxed{\displaystyle
\int_T^{2T}|P(t)|^2\,dt
\le \frac{T+2H}{1-4X/(\pi H)}\sum_{n\le X}|a_n|^2.}
\]
Indeed, integrate the translated identity over \(u\in[T-H,2T+H]\). For every \(t\in[T,2T]\), this captures at least \(\pi/X-4/H\) of the kernel mass, because the captured differences \(t-u\) include \([-H,H]\) and \(0\le k_q(s)\le 2/s^2\) off that interval. Tonelli and division by the positive captured mass give the bound. Taking \(H=\sqrt{TX}\) yields \(T+O(\sqrt{TX})\) when \(X=o(T)\).

**Verification boundary:** the full translated identity did not compile in Turn 5. The two reported failures were rewrites in `phase_transform` and `diagonal` where the target still contained `(fun a => ...) t`; explicitly exposing the pointwise equality with `change` before rewriting is an untested repair. The window bound above is likewise not a Lean result. The method gives an exact estimate for a genuinely truncated polynomial, with \(X\) bounding its length **after multiplication**. It does not control the time-dependent dual term or the truncation error for zeta, or convert the polynomial estimate into a count of simple zeros. No positive \(\kappa\) follows from the work established here.
