REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The Hardy-space approach gave a Lean-checked sufficient condition for `P` and an explicit degree-64 polynomial with squared error below \(0.03142211\) by external interval arithmetic. The missing step is an estimate tending to zero. There is also a concrete obstruction to extrapolating the computation: the fixed-cutoff model used to construct the polynomial has an off-line zero in a disk where the **actual** zeta function is bounded away from zero.

### The baseline and the zero obstruction

Write \(s=(1-w)^{-1}\), \(h(t)=\{e^t\}\) for \(t\ge0\), and
\[
(Ug)(w)=s\int_0^\infty g(t)e^{-st}\,dt.
\]
The following gives the unconditional baseline, including its exact value:
\[
\boxed{\quad \|F\|_{H^2}^2
=1+\int_1^\infty\frac{\{x\}^2}{x^2}\,dx
=\log(2\pi)-\gamma.\quad}
\]
Here is the argument, distinguishing it from the parts checked in Lean.

1. For \(\Re s>1\), summing the integrals of \(sx^{-s-1}\) over \(x\ge n\) gives \(\zeta(s)/s=\int_1^\infty\lfloor x\rfloor x^{-s-1}\,dx\). Splitting \(\lfloor x\rfloor=x-\{x\}\) gives
   \[
   (1-s^{-1})\zeta(s)=1-(s-1)\int_1^\infty\{x\}x^{-s-1}\,dx.
   \]
   The fractional-part integral is holomorphic on \(\Re s>0\). Continuation and \(x=e^t\) therefore give \(F=1-wUh\) on the disk, with \(F(0)=1\). The right-half-plane identity, holomorphy, and continuation to \(0<\Re s<1\) were checked in turn 17.
2. The Mellin isometry needed here follows already from a dense set of test functions. For \(g_n(t)=(n+1)e^{-nt}\), put \(u_n=n/(n+1)\). Then \(Ug_n=(1-u_nw)^{-1}\). The inner products on both sides agree:
   \[
   \int_0^\infty g_n(t)g_m(t)e^{-t}\,dt
   =\frac{(n+1)(m+1)}{n+m+1}
   =\sum_{k\ge0}u_n^ku_m^k .
   \]
   The span is dense in \(L^2(e^{-t}\,dt)\): under \(x=e^{-t}\) it is the polynomials in \(L^2(0,1)\). Thus \(U\) extends isometrically into \(H^2\). The extension still equals the displayed integral at each \(w\), since Cauchy–Schwarz bounds the integral functional by \(|s|/\sqrt{2\Re s-1}\), and point evaluation is continuous on \(H^2\). The monomial Gram identity elaborated in Lean; the full extension to \(h\) was not formalized.
3. The constant \(1\) is orthogonal to \(wUh\), and multiplication by \(w\) preserves the norm. Hence \(\|F\|^2=1+\int_0^\infty h(t)^2e^{-t}\,dt\), giving the stated integral by substitution. Since \(0\le\{x\}<1\), this is at most \(2\), with integrability and the bound checked in turn 16. For the exact value, integration on \([k,k+1]\) gives \(2-1/(k+1)-2k\log(1+1/k)\). Summing for \(1\le k<M\) gives
   \[
   \int_1^M\frac{\{x\}^2}{x^2}\,dx
     =2M-1-H_M-2M\log M+2\log(M!).
   \]
   Stirling's formula and \(H_M-\log M\to\gamma\) yield the boxed value. This last evaluation is an analytic result, not a Lean theorem from the run.

For a polynomial \(Q(0)=1\), put \(E(Q)=\|QF-1\|_{H^2}^2=\|QF\|_{H^2}^2-1\). If \(F(a)=0\), then \(a\ne0\). Evaluating the nonconstant coefficient series at \(a\) and applying Cauchy–Schwarz gives
\[
1\le E(Q)\sum_{j\ge1}|a|^{2j}
  = E(Q)\frac{|a|^2}{1-|a|^2}.
\]
Thus every right-strip zero \(s\) would impose the **same positive lower bound at every degree**:
\[
E(Q)\ \ge\ \frac{1-|a|^2}{|a|^2}
       \ =\ \frac{2\Re s-1}{|s-1|^2},
\qquad a=1-s^{-1}.
\]
This direction needs no Jensen formula and no assumption about zeros on the boundary. The coefficient version and its implication for Mathlib's `P` elaborated in turn 9. There is also an unconditional zeta-specific Lean result: combining turns 16 and 17 gives, at every zero with \(\Re s>1/2\),
\[
2\Re s-1\ \le\ |s-1|^2\int_1^\infty \{x\}^2x^{-2}\,dx .
\]
This is the \(Q=1\) obstruction, not a proof that there are no such zeros.

### What the polynomial fits established

For real coefficients the Gram matrix is Toeplitz. To compute its entries, let \(Jg(t)=\int_0^t g(v)\,dv\), and use the inner product with weight \(e^{-t}\). Integration gives \(U(Jg)=(1-w)Ug\), so multiplication by \(w\) acts as \(I-J\). Consequently the first Gram row is
\[
r_0=1+\langle h,h\rangle,\qquad
r_k=\langle h,(I-J)^kh\rangle-\langle h,(I-J)^{k-1}1\rangle
\quad(k\ge1).
\]
On each interval \(\log j\le t<\log(j+1)\), \(h(\log j+v)=j(e^v-1)\), allowing the iterated primitives and integrals to be enclosed directly. Turn 1 obtained these intervals for the **optimal squared excess**, in units of \(10^{-8}\):

| Degree | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| 0 | 26066139 | 26066141 |
| 1 | 14936772 | 14936777 |
| 2 | 14930182 | 14930187 |
| 3 | 12910298 | 12910358 |
| 4 | 9852820 | 9853187 |
| 5 | 7180946 | 7182474 |
| 6 | 5311903 | 5316972 |

For example, the single polynomial with ascending coefficient vector
\[
(256,93,4,-39,-54,-51,-34)/256
\]
has \(E(Q)\le348514613033/6553600000000<0.0532\). This only uses a rational quadratic-form bound, not a claim that the rounded coefficients are optimal.

For degree 64, turn 15 replaced \(h\) by \(h_K=1/2\) beyond \(T=\log K\), \(K=1024\), retaining \(h\) before \(T\). The replacement error was bounded **after multiplication by \(Q\)**. In detail, \(d=h-h_K\) satisfies \(\|d\|_2\le1/(2\sqrt K)\). Moreover \(B(x)=\{x\}(\{x\}-1)/2\) is a continuous periodic primitive of \(\{x\}-1/2\), with \(-1/8\le B\le0\) and \(B(K)=0\). For \(y\ge K\),
\[
(Jd)(\log y)=B(y)/y+\int_K^y B(x)x^{-2}\,dx
             \in[-1/(8K),0].
\]
Thus \(\|Jd\|_2\le1/(8K\sqrt K)\). Writing \(Q=Q(1)+(w-1)R\) bounds the difference of the two residual norms by
\[
\frac{|Q(1)|}{2\sqrt K}+\frac{\sum_j|R_j|}{8K\sqrt K}.
\]
Floating point selected the candidate; the model Gram enclosure, rounding to denominator \(32768\), and the last perturbation bound gave the external certificate
\[
E(Q_{64})\le
\frac{5527834538706389149668930825348481}
     {175921860444160000000000000000000000}
<0.03142211.
\]
In particular the zero obstruction excludes \(|1-1/s|\le984649/10^6\) for a right-strip zero. **This disk exclusion was not compiled in Lean.** It also leaves points arbitrarily close to the unit circle untreated.

### Why the fixed-cutoff construction stops

The zeta factor for the \(K=1024\) model is exactly
\[
G_K(s)=\sum_{n<K}n^{-s}+K^{-s}\left(\frac12+\frac K{s-1}\right).
\]
Indeed, in the floor integral the replacement makes the effective floor \(x-1/2\) for \(x\ge K\); subtracting the finite-sum tail floor \(K-1\) and integrating gives the displayed correction.

Turn 18 found a zero of **this model**, not of \(\zeta\). The certifying disk has center and radius
\[
c=\frac{549799430525+23114004795837\,i}{1099511627776},
\qquad r=2^{-31}.
\]
It lies entirely in \(1/2<\Re s<1\). Interval arithmetic gave
\[
|G_K(c)|\le 33/125000000000000,\qquad
1.13709<|G_K'(c)|<1.13710.
\]
On the disk, \(\log K<7,\ |s-1|>1,\ \Re s>0\); twice differentiating the finite formula gives \(|G_K''|<120000\). Therefore
\[
|G_K(c)|+120000r^2/2<r|G_K'(c)|.
\]
Rouché against \(G_K'(c)(s-c)\) counts exactly one zero. Substitution of the disk bounds into \((2\Re s-1)/|s-1|^2\) forces **every normalized fit to this model** to have excess greater than \(179120331/10^{15}\).

The distinction from the real function can be certified on the *same disk*. Euler–Maclaurin gives
\[
\zeta(s)=G_K(s)+\frac{sK^{-s-1}}{12}
 -\frac{s(s+1)(s+2)K^{-s-3}}{720}+\mathcal R,\qquad
|\mathcal R|\le
\frac{|s(s+1)(s+2)(s+3)|K^{-\Re s-3}}{720(\Re s+3)}.
\]
The remainder estimate uses \(|B_4(\{x\})|\le1/30\). Subtracting the upper bounds for \(G_K\), the cubic term, and the remainder from the lower bound for \(|sK^{-s-1}/12|\) gave \(|\zeta(s)|>1662197/10^{12}\) throughout. These are external interval certificates, not Lean results.

### Lean record

Here is the dependency-complete text of the principal fit criterion against the supplied library. Both declarations elaborated in turn 9; the errors in that submission were in subsequent, unrelated Fourier API probes.

```lean
open MeasureTheory Set Filter
open scoped Topology

theorem hardy_fit_zero_gap (c : ℕ → ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    {E : ℝ} (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hz : HasSum (fun k : ℕ => c k * a ^ (k + 1)) (-1)) :
    1 - ‖a‖ ^ 2 ≤ E * ‖a‖ ^ 2 := by
  let u := ‖a‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by
    dsimp [u]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have he : 0 ≤ E := by simpa using hb 0
  have hk (k : ℕ) : (‖a‖ ^ (k + 1)) ^ 2 = u * u ^ k := by
    calc
      _ = (‖a‖ ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by dsimp [u]; rw [pow_succ, mul_comm]
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * a ^ (k + 1)‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, u * u ^ k := by
    have hh := norm_sum_le (Finset.range N) (fun k => c k * a ^ (k + 1))
    simp only [norm_mul, norm_pow] at hh
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖a‖ ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k => ‖c k‖)
        (fun k => ‖a‖ ^ (k + 1))).trans (by
          simp_rw [hk]
          exact mul_le_mul_of_nonneg_right (hb N)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg hu (pow_nonneg hu _))))
  have hg := ((hasSum_geometric_of_lt_one hu hu1).mul_left u).tendsto_sum_nat
  have h := le_of_tendsto_of_tendsto' (hz.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hg) hN
  have h' : (1 : ℝ) ≤ (E * u) / (1 - u) := by
    simpa [div_eq_mul_inv, mul_assoc] using h
  simpa only [one_mul] using (le_div_iff₀ (sub_pos.mpr hu1)).mp h'

theorem P_of_hardy_polynomial_fits (Q : ℕ → Polynomial ℂ) (c : ℕ → ℕ → ℂ)
    (E : ℕ → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, E n < ε)
    (henergy : ∀ n N, (∑ k ∈ Finset.range N, ‖c n k‖ ^ 2) ≤ E n)
    (hseries : ∀ n (s : ℂ), 1 / 2 < s.re → s.re < 1 →
      HasSum (fun k : ℕ => c n k * (1 - s⁻¹) ^ (k + 1))
        ((Q n).eval (1 - s⁻¹) * ((1 - s⁻¹) * riemannZeta s) - 1)) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  let a := 1 - s⁻¹
  have ha : ‖a‖ < 1 := by
    rw [show a = (s - 1) / s by dsimp [a]; field_simp [hs], norm_div,
      div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  obtain ⟨n, hn⟩ := hsmall _ hpos
  have hc : HasSum (fun k : ℕ => c n k * a ^ (k + 1)) (-1) := by
    simpa only [hz, mul_zero, zero_sub, a] using hseries n s hl hu
  have hE : 0 ≤ E n := by simpa using henergy n 0
  have h := hardy_fit_zero_gap (c n) ha (henergy n) hc
  exact (not_lt_of_ge (h.trans (mul_le_of_le_one_right hE (by linarith only [hpos])))) hn
```

For the unconditional Mellin result, the dependency-complete source is **turn 17 verbatim, followed by turn 16 starting at `theorem hardy_fraction_energy`**; this keeps the identical `hardyFractMellin` definition only once. Both original blocks exited successfully. Their exact composition at a zero is `hardy_mellin_energy_gap hl (hardy_zero_mellin_constraint hl hz)`.

Turn 19 also compiled a restriction on possible constructions: if \(|F(ru)|\le L(1-r)\) along a radius to a boundary zero, \(L\ge1\), and \(B=\sum_j|Q_j|\), then \(27LBE(Q)\ge8\). Indeed, at \(r=1-1/(3LB)\) one has \(|QF|\le1/3\), so \(|QF-1|\ge2/3\); coefficient evaluation gives \(E(Q)\ge(4/9)(1-r^2)/r^2\ge(8/9)(1-r)\). Thus even a *boundary* zero prevents a construction with both vanishing error and uniformly bounded coefficient sum. No separate axiom audit was performed.

**Assessment:** the fixed-\(K=1024\) model is ruled out as a route to vanishing *model* error. The Hardy criterion for the actual function remains valid, but the computations provide neither `hsmall` for a varying family nor a zero of the actual function in the open disk.
