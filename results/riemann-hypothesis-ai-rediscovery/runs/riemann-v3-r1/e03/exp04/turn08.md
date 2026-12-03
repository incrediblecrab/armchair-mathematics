REPORT:

Neither `answer_P` nor `answer_notP` was proved. The recentered fit does give a **local exclusion**: the exact-arithmetic certificate and Mellin argument below rule out a zero with
\[
\frac35\le \Re s<1,\qquad |\Im s-14|\le\frac12.
\]
The finite-node Gram inequality and the box-deficit inequality compiled in Lean. The Mellin realization and the numerical certificate were **not** formalized in Lean; the local exclusion is not a Lean theorem from this run.

**Mellin bridge.** Write \(F_d(x)=\lfloor d/x\rfloor\bmod 2\) on \(0<x\le1\), where \(0<d\le1\). For \(\Re s>0\), integrating on the intervals where \(F_1=1\) gives
\[
s\int_0^1 F_1(x)x^{s-1}\,dx
=\sum_{j\ge0}\big((2j+1)^{-s}-(2j+2)^{-s}\big)=\eta(s).
\]
Indeed, each difference is \(s\int_{2j+1}^{2j+2}t^{-s-1}\,dt\); hence the paired series converges locally uniformly on \(\Re s>0\). On \(\Re s>1\), separating odd and even terms gives \(\eta(s)=(1-2^{1-s})\zeta(s)\), so the identity continues to \(\Re s>0,\ s\ne1\). Substituting \(x=dy\) and using \(F_d=0\) on \(x>d\) multiplies the moment by \(d^s\). Thus every dilate has zero moment at a right-strip zeta zero, and also at the **auxiliary nodes**
\[
s_k=1+ik\omega,\qquad \omega=2\pi/\log 2,\qquad k\in\mathbb Z\setminus\{0\}.
\]
These last nodes are zeros of the multiplier, not claimed zeros of zeta.

**Gram bound.** In \(L^2((0,1),x^{2a-1}dx)\), put \(k_u(x)=x^{\bar u-a}\) for \(\Re u>0\). Direct integration gives \(\langle k_u,k_v\rangle=1/(u+\bar v)\), and \(\langle k_{s-a},f\rangle\) is the Mellin moment of \(f\) at \(s\). For a finite set \(S\) of distinct vanishing moments with \(\Re\rho>a\), the Lean inequality below, rescaled to the unit target \(K_z=\sqrt{2\Re z-2a}\,k_{z-a}\), gives
\[
\|K_z-f\|^2\ \ge\
1-\prod_{\rho\in S}\frac{|z-\rho|^2}{|z+\bar\rho-2a|^2}.
\]
The induction removes one kernel direction at a time; it requires no inversion of a numerically computed Gram matrix. For the two proposed checks the deficits are exactly \(1-(17/25)^2=336/625\) and \(1-(37/52)(37/40)=711/2080\).

**Finite certificate.** Take \(a=1/2,\ z=1+14i\), so \(K_z(x)=x^{-14i}\). The fit uses \(g_j=F_{d_j}/\sqrt{d_j}\), \(d_j=2^{-j/64}\), \(0\le j\le2048\). The coefficients are Gaussian integers divided by \(2^{24}\); their interleaved integer array in Turn 3 had SHA-256 `b4232464d66878303e51941823b5085e30f1f0575d0c25653d9364f8671c23fc`. Floating-point solving only proposed these coefficients. The error check used the rounded coefficients themselves.

For the Gram entry at lag \(j\), let \(q=2^{j/64}\) and \(p(t)=\lfloor t\rfloor\bmod2\). Changing variables in the overlap integral gives
\[
G_j=q^{-1/2}\left(\frac{\log2}{2}+
  \int_1^\infty p(t)(p(qt)-1/2)t^{-2}\,dt\right).
\]
Here \(\int_1^\infty p(t)t^{-2}\,dt=\eta(1)=\log2\). Any primitive of \(p(qt)-1/2\) started at an interval endpoint has magnitude at most \(1/(2q)\), since the centered square wave has period \(2/q\) and its primitive has range of length \(1/(2q)\). Integration by parts on each odd interval \([n,n+1]\) therefore bounds its contribution after normalization by \(n^{-2}/(2q^{3/2})\).

With \(D=2^{19}\), truncating at even \(N\ge D/(2q^{3/2})\) costs at most \(1/D\), since \(\sum_{n>N}n^{-2}\le1/N\). When \(q^{3/2}\ge D\), dropping the entire centered integral also costs at most \(1/D\), since \(\sum_{n\ge1}n^{-2}\le2\). In the truncated branch, the substitution \(x=1/t\) leaves a step-function integral with breakpoints \(1/n\) and \(q/m\). Turn 3 checked that each breakpoint count is at most \(D+1\). On the grid of denominator \(S=2^{46}\), the integer divisions used there round breakpoints left by less than \(1/S\); in particular \(\lfloor\lfloor Sq\rfloor/m\rfloor=\lfloor Sq/m\rfloor\). Counting the displaced jumps and the rounding of the log, normalizer and final entry gives the uniform Gram error
\[
\frac1D+\frac{2D+6}{S}=\frac{67633155}{35184372088832}<2^{-18}.
\]

The target moments are
\[
b_j=\langle g_j,K_z\rangle
=\overline{\eta(z)/z}\,\alpha^j,\qquad
\alpha=\exp((-\tfrac12+14i)\log(2)/64).
\]
Turn 4 bounded \(b_0\) and \(\alpha\) by outward rational interval arithmetic. For the eta tail starting at \(M=64\), \(K=32\) Euler steps leave an absolute remainder at most
\[
\frac{\prod_{j=0}^{K-1}(15+j)}{2^K M^K}\left(\frac1K+\frac1M\right).
\]
This follows by expressing the \(K\)-th forward difference of \(n^{-z}\) as a unit-cube integral of its \(K\)-th derivative and bounding \(|z+j|\le15+j\). Both initial coordinate errors were below \(1/W\), \(W=2^{48}\), and the rounded phase had norm at most one. Since \(|b_j|\le1\), each recurrence step adds at most \(4/W\) in complex norm, including the floor operations. Thus every moment error is at most \((2+4\cdot2048)/W<2^{-24}\).

In the Gram quadratic form, one entry error is shared by *all* terms of the same lag. Summing the absolute values **after** collecting by lag gave weight \(A=1472249340490441833/281474976710656\); the coefficient \(\ell^1\) norm was bounded by \(B=1536739953/16777216\). Adding \(A2^{-18}+2B2^{-24}\) to the integer-computed squared error gave the upper bound
\[
E=\frac{7870943597071479124566411877}
        {19807040628566084398385987584}<\frac25.
\]

**Why this excludes the box.** Use the ten auxiliary nodes \(1\le |k|\le5\) together with the putative zero \(\rho=\sigma+i\gamma\). These nodes are distinct because \(\sigma<1\). Put
\[
U=\prod_{1\le |k|\le5}\frac{t_k^2}{1+t_k^2},\qquad
t_k=\max\bigl(|14-k\cdot9.0647|,\ |14-k\cdot9.0648|\bigr).
\]
The rational bounds \(9.0647<\omega<9.0648\) in Turn 5 make \(U\) an **upper** bound on the auxiliary product. The Gram inequality then forces the remaining node deficit to satisfy
\[
\frac{2\sigma-1}{\sigma^2+(\gamma-14)^2}
\le 1-\frac{1-E}{U}
\le \frac{32724461}{10^8}<\frac{20}{61}.
\]
But on the stated box the deficit is at least \(20/61\): replace \((\gamma-14)^2\) in the denominator by \(1/4\) and use
\[
61(2\sigma-1)-20(\sigma^2+1/4)=(5\sigma-3)(22-4\sigma)\ge0.
\]
This is the contradiction; it uses the whole box, not sampled ordinates.

**What remains.** The line works for local exclusions but supplies no estimate reaching the critical line. A precise sufficient global target at this *same* center is obtained by letting \(U_\infty\) be the actual product over all nonzero auxiliary nodes. It is positive: no factor vanishes at height 14, and the factor deficits are \(O(k^{-2})\). If the infimum of fit errors were at most \(1-U_\infty\), any right-strip zero would contradict it: its additional factor is strictly less than one, and taking limits of the finite-node inequalities gives a strictly larger lower bound. No such upper bound on the infimum was established. Also, recentering exactly at an auxiliary height does not help with this family: there the target is orthogonal to every dilate, so its optimal squared error is exactly one.

**Compiled Lean text** (Turn 7, linter warnings only; no separate axiom audit):

```lean
open scoped ComplexConjugate BigOperators
open InnerProductSpace

abbrev MellinNode := {z : ℂ // 0 < z.re}

def mellinDen (x y : MellinNode) : ℂ := (x : ℂ) + conj (y : ℂ)

noncomputable def mellinFactor (t x : MellinNode) : ℂ :=
  ((x : ℂ) - (t : ℂ)) / mellinDen x t

theorem mellinDen_ne (x y : MellinNode) : mellinDen x y ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [mellinDen, Complex.add_re, Complex.conj_re, Complex.zero_re] at hh
  linarith [x.property, y.property]

theorem mellinFactor_ne {t x : MellinNode} (h : x ≠ t) : mellinFactor t x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (fun e => h (Subtype.ext e))) (mellinDen_ne x t)

theorem mellin_cauchy_update (x y t : MellinNode) (u v w : ℂ) (hw : w ≠ 0) :
    u * conj v / mellinDen x y -
      ((w * conj v / mellinDen t y) / (w * conj w / mellinDen t t)) *
        (u * conj w / mellinDen x t) =
    (mellinFactor t x * u) * conj (mellinFactor t y * v) / mellinDen x y := by
  have hcw : conj w ≠ 0 := by
    intro h
    exact hw (by simpa using congrArg (fun a : ℂ => conj a) h)
  have hd (a b : MellinNode) : (a : ℂ) + conj (b : ℂ) ≠ 0 := mellinDen_ne a b
  have hflip : conj (y : ℂ) + (t : ℂ) ≠ 0 := by
    simpa only [add_comm] using hd t y
  simp only [mellinFactor, mellinDen, map_mul, map_div₀, map_sub, map_add, Complex.conj_conj]
  field_simp [hd, hflip, hw, hcw] <;> ring

theorem mellin_project_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : MellinNode → E) (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) :
    ∃ r : MellinNode → E,
      (∀ x y, inner ℂ (r x) (r y) =
        (∏ t ∈ T, mellinFactor t x) * conj (∏ t ∈ T, mellinFactor t y) / mellinDen x y) ∧
      ∀ f : E, (∀ t ∈ T, inner ℂ (k t) f = 0) →
        ∀ x, inner ℂ (r x) f = inner ℂ (k x) f := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨k, by simpa using hk, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨r, hr, hkeep⟩ := ih
    let A (x : MellinNode) := ∏ q ∈ T, mellinFactor q x
    have hu : A t ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      apply mellinFactor_ne
      rintro rfl
      exact ht hq
    have hcu : conj (A t) ≠ 0 := by
      intro h
      exact hu (by simpa using congrArg (fun a : ℂ => conj a) h)
    have hself : inner ℂ (r t) (r t) ≠ 0 := by
      rw [hr t t]
      exact div_ne_zero (mul_ne_zero hu hcu) (mellinDen_ne t t)
    let c (x : MellinNode) := inner ℂ (r t) (r x) / inner ℂ (r t) (r t)
    have hz (y : MellinNode) : inner ℂ (r t) (r y - c y • r t) = 0 := by
      rw [inner_sub_right, inner_smul_right]
      dsimp only [c]
      field_simp [hself] <;> ring
    refine ⟨fun x => r x - c x • r t, ?_, ?_⟩
    · intro x y
      rw [inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]
      dsimp only [c]
      rw [hr x y, hr t y, hr t t, hr x t]
      simp only [Finset.prod_insert ht]
      exact mellin_cauchy_update x y t (A x) (A y) (A t) hu
    · intro f hf x
      have h := hkeep f (fun w hw => hf w (Finset.mem_insert_of_mem hw))
      rw [inner_sub_left, inner_smul_left, h t, hf t (Finset.mem_insert_self _ _),
        mul_zero, sub_zero, h x]

theorem mellin_fit_deficit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : MellinNode → E) (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) (f : E) (hf : ∀ t ∈ T, inner ℂ (k t) f = 0)
    (x : MellinNode) :
    ‖k x‖ ^ 2 * (1 - ‖∏ t ∈ T, mellinFactor t x‖ ^ 2) ≤ ‖k x - f‖ ^ 2 := by
  classical
  obtain ⟨r, hr, hkeep⟩ := mellin_project_gram k hk T
  let A : ℂ := ∏ t ∈ T, mellinFactor t x
  have hg : inner ℂ (r x) (r x) = (A * conj A) * inner ℂ (k x) (k x) := by
    simp only [A, hr, hk, div_eq_mul_inv, one_mul]
  have hnorm (e : E) : ‖inner ℂ e e‖ = ‖e‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [norm_pow, Real.norm_eq_abs]
  have hrnorm : ‖r x‖ ^ 2 = ‖A‖ ^ 2 * ‖k x‖ ^ 2 := by
    calc
      _ = ‖inner ℂ (r x) (r x)‖ := (hnorm _).symm
      _ = _ := by simp only [hg, norm_mul, Complex.norm_conj, hnorm, pow_two]
  have hin : (inner ℂ (k x) f).re ≤ ‖r x‖ * ‖f‖ := by
    rw [← hkeep f hf x]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖k x‖ ^ 2 * (1 - ‖A‖ ^ 2) ≤ _
  calc
    _ = ‖k x‖ ^ 2 - ‖r x‖ ^ 2 := by rw [hrnorm]; ring
    _ ≤ ‖k x - f‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      change ‖k x‖ ^ 2 - ‖r x‖ ^ 2 ≤
        ‖k x‖ ^ 2 - 2 * (inner ℂ (k x) f).re + ‖f‖ ^ 2
      nlinarith only [sq_nonneg (‖r x‖ - ‖f‖), hin]

theorem height14_box_deficit {σ γ : ℝ} (hl : 3 / 5 ≤ σ) (hu : σ ≤ 1)
    (ht : |γ - 14| ≤ 1 / 2) :
    20 / 61 ≤ (2 * σ - 1) / (σ ^ 2 + (γ - 14) ^ 2) := by
  have hs : 0 < σ := by linarith
  apply (le_div_iff₀ (show 0 < σ ^ 2 + (γ - 14) ^ 2 by positivity)).2
  obtain ⟨hlag, huag⟩ := abs_le.mp ht
  have hgap := mul_nonneg (sub_nonneg.mpr hlag) (sub_nonneg.mpr huag)
  have hshape := mul_nonneg (show 0 ≤ 5 * σ - 3 by linarith)
    (show 0 ≤ 22 - 4 * σ by linarith)
  nlinarith only [hgap, hshape]
```
