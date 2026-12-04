REPORT:

Neither `answer_P` nor `answer_notP` is established. **The Poisson identity compiled in Lean.** On paper, the Mellin identity holds with absolute interchange on \(1/2<\Re z<1\), and the proposed negative-part estimate would imply `P`. The missing step is arithmetic: bounding the negative part **after** summing over \(n\). Taking negative parts term by term provably loses a factor of order \(X^{1/4}\) relative to the target exponent.

**Poissonization.** Write \(\phi(t)=1-e^{-t}\), \(u_n=n^{-2}\), and \(S_K=\sum_{k<K}c_k\). Turn 5 compiled the identity
\[
e^{-x}\sum_{K\ge0}\frac{x^K}{K!}S_K
=A(x):=\sum_{n\ge1}\mu(n)\phi(x/n^2),\qquad x\ge0.
\]
The interchange is absolute: the finite geometric sum gives \(1-(1-u_n)^K\), whose Poisson average is \(\phi(xu_n)\), and \(\sum_n|\mu(n)|\phi(xu_n)\le x\sum_n n^{-2}\). The Lean sum starts at \(n=0\); its extra term vanishes.

**Mellin identity, on paper.** Put \(\sigma=\Re z\). For \(0<\sigma<1\), integration by parts gives
\[
\int_0^\infty \phi(t)t^{-z-1}\,dt
=\frac1z\int_0^\infty e^{-t}t^{-z}\,dt
=\frac{\Gamma(1-z)}z.
\]
Indeed \(0\le\phi(t)\le\min(t,1)\), so the boundary term \(t^{-z}\phi(t)\) vanishes at both ends. Substitution \(x=n^2t\) gives the factor \(n^{-2z}\). For \(1/2<\sigma<1\), the sum of the integrals of the absolute values is
\[
\frac{\Gamma(1-\sigma)}{\sigma}\sum_{n\ge1}|\mu(n)|n^{-2\sigma}<\infty.
\]
Thus Fubini applies. The absolutely convergent Euler product gives \(\sum_n\mu(n)n^{-2z}=1/\zeta(2z)\), hence
\[
\boxed{\displaystyle \int_0^\infty A(x)x^{-z-1}\,dx
=\frac{\Gamma(1-z)}{z\zeta(2z)}.}
\]

**Why the one-sided estimate suffices.** Let \(A_\pm=\max(\pm A,0)\), \(T_\pm(z)=\int_1^\infty A_\pm(x)x^{-z-1}\,dx\), and \(H(z)=\int_0^1 A(x)x^{-z-1}\,dx\). The bound \(|A(x)|\le x\zeta(2)\) makes \(H\) holomorphic for \(\Re z<1\). For \(x\ge1\), splitting \(\sum_n\min(1,x/n^2)\) at \(\lceil\sqrt x\rceil\) gives \(|A(x)|\le 2\sqrt{x}+1\). Thus both tails converge for \(\Re z>1/2\).

Suppose that, for every \(\varepsilon>0\), \(\int_X^{2X} A_-(x)\,dx\ll_\varepsilon X^{5/4+\varepsilon}\) for every dyadic \(X\ge1\). On \(\Re z\ge\sigma>1/4\), each shell contributes at most \(O_\varepsilon(X^{1/4+\varepsilon-\sigma})\) to the absolute transform. Taking \(\varepsilon<\sigma-1/4\) and summing geometrically makes \(T_-\) holomorphic on \(\Re z>1/4\). Initially,
\[
T_+(z)=\frac{\Gamma(1-z)}{z\zeta(2z)}-H(z)+T_-(z).
\]
The right side is meromorphic throughout \(1/4<\Re z<1\) and regular at every **real** point there. In particular \(1/\zeta(2z)\) has a zero, not a pole, at \(z=1/2\). For \(1/4<z<1/2\), the alternating eta series is strictly positive by grouping consecutive pairs, and \(1-2^{1-2z}\ne0\), so \(\zeta(2z)\ne0\).

Here positivity of \(A_+\) matters. If its tail transform had convergence abscissa \(a>1/4\), then \(a\le1/2\), and the displayed continuation would be holomorphic in a disk of radius \(r>0\) about \(a\). Choose \(b=a+r/4\), shrinking \(r\) to keep the disk in the strip. At \(b\), differentiation under the convergent integral gives
\[
(-1)^kT_+^{(k)}(b)=\int_1^\infty A_+(x)x^{-b-1}(\log x)^k\,dx;
\]
each log power is absorbed by \(x^{(b-a)/2}\). The Taylor series at \(b\) converges at \(b-r/2\). Its terms there are nonnegative, so monotone convergence identifies its finite sum with \(\int_1^\infty A_+(x)x^{-(b-r/2)-1}\,dx\). This contradicts \(b-r/2<a\). Consequently \(T_+\) too is holomorphic on \(\Re z>1/4\). By the meromorphic identity theorem, \(H+T_+-T_-\) then rules out any pole of the boxed expression in \(1/4<\Re z<1\). A zero \(\rho\) with \(1/2<\Re\rho<1\) would give such a pole at \(z=\rho/2\), since Gamma has no zero there. This is precisely the exclusion needed by `P_iff_right_half_strip`.

**An obstruction to proving the estimate without cancellation.** Take \(N=2^j\), \(j\ge1\), and \(X=N^2\). At least \(N/4\) odd integers \(m\le N\) are squarefree: of the \(N/2\) odd integers, at most
\[
N\sum_{k\ge1}(2k+1)^{-2}
\le \frac N4\sum_{k\ge1}\frac1{k(k+1)}=\frac N4
\]
are divisible by an odd square greater than one. For each such squarefree \(m\), exactly one of \(m,2m\) has Möbius value \(-1\), and the pairs are disjoint. Both indices are at most \(2N\). For \(X\le x\le2X\) each selected negative term therefore has weight at least \(1-e^{-1/4}\). It follows that
\[
\int_X^{2X}\sum_{\mu(n)=-1}\phi(x/n^2)\,dx
\ \ge\ \frac{1-e^{-1/4}}4\,X^{3/2}.
\]
This is a lower bound on the **termwise majorant**, not on \(A_-\). It rules out that majorant for every \(\varepsilon<1/4\), without ruling out the requested signed estimate. The continuation argument is viable; it supplies no bound on this cancellation.

**Lean record.** The following is the compiled turn-5 proof text for the Poisson identity and its dependencies. The finite-support variant `poissonNewton_finite` also compiled in turn 2. The Mellin proof did **not** compile: turn 7 left failures in the norm-of-real-cast rewrite, the derivative identification for `poissonNewton_phi`, and the orientation of a nonzero hypothesis at the endpoint. No compiled Mellin or Landau result, or separate axiom audit, is claimed.

```lean
open scoped BigOperators
open NormedSpace

theorem poissonNewton_partial_kernel (u : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, u * (1 - u)^k) = 1 - (1 - u)^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem poissonNewton_scalar (x u : ℝ) :
    HasSum (fun K : ℕ =>
      (Real.exp (-x) * x^K / (K.factorial : ℝ)) * (1 - (1 - u)^K))
      (1 - Real.exp (-x * u)) := by
  have hex (t : ℝ) :
      HasSum (fun K : ℕ => t^K / (K.factorial : ℝ)) (Real.exp t) := by
    simpa only [Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp t
  have he : Real.exp (-x) * (Real.exp x - Real.exp (x * (1 - u))) =
      1 - Real.exp (-x * u) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -x + x * (1 - u) = -x * u by ring]
  rw [← he]
  convert ((hex x).sub (hex (x * (1 - u)))).mul_left (Real.exp (-x)) using 1
  funext K
  simp only [mul_pow]
  ring

theorem poissonNewton_infinite {ι : Type*} (a u : ι → ℝ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (ha : Summable (fun n => |a n| * u n)) {x : ℝ} (hx : 0 ≤ x) :
    let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
    Summable (fun p : ι × ℕ => a p.1 * (w p.2 * (1 - (1 - u p.1)^p.2))) ∧
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
      ∑' n, a n * (1 - Real.exp (-x * u n)) := by
  classical
  let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
  let f := fun (n : ι) (K : ℕ) => a n * (w K * (1 - (1 - u n)^K))
  let g := fun (n : ι) (K : ℕ) => |a n| * (w K * (1 - (1 - u n)^K))
  have hw (K : ℕ) : 0 ≤ w K := by dsimp [w]; positivity
  have hp (n : ι) (K : ℕ) : (1 - u n)^K ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (hu n).2) (by linarith [(hu n).1])
  have ht (n : ι) (K : ℕ) := sub_nonneg.mpr (hp n K)
  have hg (n : ι) : HasSum (g n) (|a n| * (1 - Real.exp (-x * u n))) :=
    (poissonNewton_scalar x (u n)).mul_left _
  have hg0 (n : ι) (K : ℕ) : 0 ≤ g n K :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (hw K) (ht n K))
  have hG : Summable (Function.uncurry g) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry g)
      (fun p => hg0 p.1 p.2)).mpr
    refine ⟨fun n => (hg n).summable, ?_⟩
    change Summable (fun n => ∑' K, g n K)
    apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (hg0 n)) _ (ha.mul_left x)
    intro n
    rw [(hg n).tsum_eq]
    calc
      _ ≤ |a n| * (x * u n) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-x * u n)]) (abs_nonneg _)
      _ = _ := by ring
  have hf : Summable (Function.uncurry f) := by
    apply hG.of_norm_bounded
    rintro ⟨n, K⟩
    change ‖a n * (w K * (1 - (1 - u n)^K))‖ ≤ |a n| * (w K * (1 - (1 - u n)^K))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hw K) (ht n K))]
  have hrow (k : ℕ) : Summable (fun n => a n * (u n * (1 - u n)^k)) := by
    apply ha.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (hu n).1 (pow_nonneg (sub_nonneg.mpr (hu n).2) k))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hu n).1 (hp n k)) (abs_nonneg _)
  have hS (K : ℕ) : HasSum (fun n => a n * (1 - (1 - u n)^K))
      (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) := by
    have H : HasSum (fun n => ∑ k ∈ Finset.range K, a n * (u n * (1 - u n)^k))
        (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) :=
      hasSum_sum (fun k _ => (hrow k).hasSum)
    convert H using 1
    funext n
    rw [← Finset.mul_sum, poissonNewton_partial_kernel]
  refine ⟨hf, ?_⟩
  calc
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
        ∑' K : ℕ, ∑' n, f n K := by
      apply tsum_congr
      intro K
      rw [← (hS K).tsum_eq, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [f]
      ring
    _ = ∑' n, ∑' K, f n K := hf.tsum_comm
    _ = _ := tsum_congr (fun n => ((poissonNewton_scalar x (u n)).mul_left (a n)).tsum_eq)

theorem poissonNewton_moebius {x : ℝ} (hx : 0 ≤ x) :
    let u := fun n : ℕ => ((n : ℝ)^2)⁻¹
    let a := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    (∑' K : ℕ, (Real.exp (-x) * x^K / (K.factorial : ℝ)) *
      (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
      ∑' n, a n * (1 - Real.exp (-x * u n)) := by
  let u := fun n : ℕ => ((n : ℝ)^2)⁻¹
  let a := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
  have hu (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
    refine ⟨inv_nonneg.mpr (sq_nonneg _), ?_⟩
    cases n with
    | zero => norm_num [u]
    | succ k =>
      have h : (1 : ℝ) ≤ (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
      change ((k.succ : ℝ)^2)⁻¹ ≤ 1
      rw [← one_div, div_le_iff₀ (by positivity : 0 < (k.succ : ℝ)^2), one_mul]
      nlinarith
  have huSum : Summable u := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have ha : Summable (fun n => |a n| * u n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (hu n).1) _ huSum
    intro n
    have h : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hu n).1
  exact (poissonNewton_infinite a u hu ha hx).2
```
