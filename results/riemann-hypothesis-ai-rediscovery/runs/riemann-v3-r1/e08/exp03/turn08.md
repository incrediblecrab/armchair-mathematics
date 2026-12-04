REPORT:
Neither `answer_P` nor `answer_notP` was proved. The strongest unconditional result was an external interval certificate that the filled \(F(w)=w\zeta((1-w)^{-1})\) has **no zero on \(|w|\le 1999/2000\)**. Thus no radial Toeplitz test on that disk can refute \(P\), even with zero-free preconditioning. The numerical certificate was not formalized in Lean.

**What the test detects.** Let \(G=QF\), with real Taylor coefficients and \(G(0)=1\). Put \(R=G-1\), \(u_j=r^j[w^j]R\), and \(b_j=r^j[w^j](R-\log G)\), taking the logarithm from its germ at zero. The tested entries are
\[
m_k=\sum_{j\ge0}u_j u_{j+k}+b_k,\qquad m_0=\sum_{j\ge0}u_j^2.
\]
If \(G\) has no zero on the closed disk of radius \(r\), its normalized analytic logarithm exists there. The \(m_k\) are then Fourier coefficients of the nonnegative density
\[
W=|R|^2+2\Re(R-\log G)=|G|^2-1-\log |G|^2\ge0.
\]
Consequently the form on indices \(e_i\) and real weights \(v_i\) is the circle average of \(W\,|\sum_i v_i e^{\mathrm i e_i\theta}|^2\), so it is nonnegative.

Conversely, if every tested form is nonnegative, the two weights \((1,\pm1)\) at indices \((0,k)\) give \(|m_k|\le m_0\). Cauchy–Schwarz bounds the autocorrelation by \(m_0\), so \(|b_k|\le2m_0\). The rescaled \(b\)-series therefore converges throughout the open unit disk. The identity \(G=\exp(R-b)\), initially an identity of germs in the rescaled variable, extends throughout that disk and excludes zeros. Thus larger matrices can improve a **finite** test; one does not need them for the converse if *all* two-index tests are known.

**Toy and actual determinants.** For \(G=1-2w\), \(r=9/10\), the logarithm germ gives normalized lags \(m_k/m_0=(2r)^{k-2}/k\) for \(k\ge2\), and \(m_1=0\). On indices \((0,1,4)\) the normalized matrix is
\[
\begin{pmatrix}
1&0&81/100\\
0&1&3/5\\
81/100&3/5&1
\end{pmatrix}.
\]
Its two-index principal minors are \(1,3439/10000,16/25\), yet its determinant is **\(-161/10000\)**. The integer vector \((81,60,-100)\) gives form value \(-161\).

For the actual \(F\), with \(Q=1\) and the same radius and indices, the normalized determinant instead lies in
\[
[0.94703655023603,\;0.94703655023604].
\]
This enclosure includes the autocorrelation tail. Turn 2 enclosed the first 256 radial coefficients by Euler–Maclaurin and computed the four needed logarithm coefficients by the formal identity \(G'=G(\log G)'\). The floor-integral identity
\[
F(w)-1=-ws\int_1^\infty \{x\}x^{-s-1}\,dx,\qquad s=(1-w)^{-1},
\]
gives \(|F-1|<8\) on \(|w|=99/100\), since \(|s|/\Re s\le(1-|w|^2)^{-1/2}\). Cauchy's bound thus gives \(|u_j|\le8t^j\), \(t=10/11\), and the omitted lag-\(k\) autocorrelation is at most \(64t^{514-k}/(1-t^2)\) in absolute value. The same coefficient calculation gave \(\sup_{|w|\le19/20}|F(w)-1|\le0.877106\).

**Preconditioned certificate.** At \(r=1999/2000\), the successful polynomial was
\[
Q(w)=1+\frac{23895w-52590w^5-8574w^6+12941w^8}{100000}.
\]
Its nonconstant coefficient absolute sum is \(0.98\), so \(Q\) is zero-free even on the closed unit disk. Turn 5 obtained the following outward-rounded bounds for \(H=QF-1\), parametrizing the upper semicircle by \(w=r(y+\mathrm i)/(y-\mathrm i)\). Conjugation covers the lower semicircle.

| Range of \(y\) | Upper bound on \(|H|\) |
|---|---:|
| \([0,4]\) | \(976342/10^6\) |
| \([4,256]\) | \(958998/10^6\) |
| \([256,\infty]\) | \(37453/100000\) |

The first two bounds cover the arcs **between** samples. Node values used interval Euler–Maclaurin at cutoff 64 with ten Bernoulli corrections. On these nodes \(|s|<130\), and the absolute remainder was bounded by \(4\prod_{j=0}^{19}(130+j)/(6^{20}\cdot19\cdot64^{19})\). For interpolation with mesh \(h\), a cubic through four consecutive nodes differs from the central linear interpolant by at most one eighth of the largest enclosed second difference. Cauchy's derivative bound adds at most \((9/16)M(h/\delta)^4\) for the cubic remainder, where \(M\) bounds \(|H|\) on complex \(y\)-disks of radius \(\delta\). The two arcs used \((h,\delta,M)=(1/80,1/4,8192)\) and \((1/20,1/2,256)\). On the last arc, \(\Re s>8\) gives \(|\zeta(s)-1|<1/64\); also \(|w-1|<1/100\) and \(\sup_{|w|\le1}|(wQ)'|<10\). These give the third bound directly. By the maximum modulus principle, \(|QF-1|<1\) on the entire closed disk, hence \(F\ne0\) there.

**What remains.** For \(s\ne0\), squaring \(|s-1|\le r|s|\) gives
\[
|1-s^{-1}|\le r\quad\Longleftrightarrow\quad (1-r^2)|s|^2\le2\Re s-1.
\]
Thus any right-strip counterexample must satisfy \(0<2\Re s-1<(3999/4000000)|s|^2\). This leaves points arbitrarily close to the critical line and points at arbitrarily large height. The sampled fits at \(r=9999/10000\) did not attain \(\sup|QF-1|<1\); failure of that sufficient bound is **not** a negative Toeplitz form. The line works for finite exclusions, but no estimate here persists as \(r\uparrow1\), and no negative form was found for the actual \(F\).

**Lean record.** Turn 6 compiled the two lemmas below. Turn 7 did not compile as a file: in `radial_toeplitz_of_density`, after `apply integral_nonneg`, the pointwise goal retained a function-space zero and order instance that did not match the scalar `mul_nonneg` proof under `simpa`. The integral argument above is therefore reported on paper, not as a compiled lemma. No separate axiom audit was performed.

```lean
open Filter
open scoped Topology BigOperators

theorem radial_toeplitz_germ_nonzero (F : ℂ → ℂ) (m b : ℕ → ℝ)
    (hauto : ∀ k, |m k - b k| ≤ m 0)
    (hform : ∀ (n : ℕ) (e : Fin n → ℕ) (v : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, v i * v j * m (max (e i) (e j) - min (e i) (e j)))
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hgerm : F =ᶠ[𝓝 0] (fun w : ℂ => Complex.exp
      (F w - 1 - ∑' k : ℕ, (b k : ℂ) * w ^ k))) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0 := by
  have hm0 : 0 ≤ m 0 := (abs_nonneg _).trans (hauto 0)
  have hb (k : ℕ) : |b k| ≤ 2 * m 0 := by
    have hp := hform 2 ![0, k] ![1, 1]
    have hn := hform 2 ![0, k] ![1, -1]
    simp [Fin.sum_univ_two] at hp hn
    obtain ⟨hl, hu⟩ := abs_le.mp (hauto k)
    apply abs_le.mpr
    constructor <;> linarith
  let B (z : ℂ) := ∑' k : ℕ, (b k : ℂ) * z ^ k
  let U := Metric.ball (0 : ℂ) 1
  have hB : DifferentiableOn ℂ B U := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [U, Metric.mem_ball] using hz
    let r := (1 + ‖z‖) / 2
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have hr : r < 1 := by dsimp [r]; linarith
    have hr0 := (norm_nonneg z).trans hzr.le
    have hsum := (summable_geometric_of_lt_one hr0 hr).mul_left (2 * m 0)
    have bound (k : ℕ) (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) r) :
        ‖(b k : ℂ) * x ^ k‖ ≤ 2 * m 0 * r ^ k := by
      have hxr : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      calc
        _ = |b k| * ‖x‖ ^ k := by simp [norm_mul, norm_pow, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul (hb k) (pow_le_pow_left₀ (norm_nonneg x) hxr.le k)
          (pow_nonneg (norm_nonneg x) k) (by linarith)
    have hd : DifferentiableOn ℂ B (Metric.ball 0 r) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun k => by fun_prop) Metric.isOpen_ball bound
    have hz' : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hzr
    exact ((hd z hz').differentiableAt (Metric.isOpen_ball.mem_nhds hz')).differentiableWithinAt
  have hopen : IsOpen U := Metric.isOpen_ball
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (F w - 1 - B w)) U := by
    intro w hw
    exact (Complex.differentiableAt_exp.comp w (((hF w hw).differentiableAt.sub_const 1).sub
      ((hB w hw).differentiableAt (hopen.mem_nhds hw)))).differentiableWithinAt
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd hopen)
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    (show (0 : ℂ) ∈ U from Metric.mem_ball_self (by norm_num)) hgerm
  intro w hw
  exact fun hz => Complex.exp_ne_zero _ ((heq hw).symm.trans hz)

theorem radial_toy_negative_form :
    let m (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 0 else
      (2 * (9 / 10 : ℝ)) ^ (k - 2) / (k : ℝ)
    let e : Fin 3 → ℕ := ![0, 1, 4]
    let v : Fin 3 → ℝ := ![81, 60, -100]
    (∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < 1 - (m k) ^ 2) ∧
      (∑ i, ∑ j, v i * v j * m (max (e i) (e j) - min (e i) (e j))) = -161 := by
  dsimp only
  constructor
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  · norm_num [Fin.sum_univ_three, max_def, min_def]
```
