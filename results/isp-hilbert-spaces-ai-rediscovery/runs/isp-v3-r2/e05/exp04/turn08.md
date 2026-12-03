REPORT:

Neither `answer_P` nor `answer_notP` is proved. The strongest result is a **zero-gap theorem for the binary example**: if the fresh-coordinate increments \(d_j\) are nonnegative, \(\sum_j d_j^2<\infty\), and \(\sum_j d_j>1\) (possibly \(+\infty\)), then
\[
x=e_0+\sum_j d_j e_{2^j}
\]
is cyclic. Thus the positive harmonic and dyadic-block harmonic constructions cannot give the proposed witness. For the latter, the squared gap is still above \(0.4833\) at degree \(255\), but an explicit polynomial certificate takes it below \(1/1000\). The sum-one geometric construction remains unresolved.

**Exact fresh-coordinate cost.** Write \(E_n=\operatorname{span}(e_0,\ldots,e_{n-1})\), and let \(J_m e_i=e_{m+i}\). In column \(i\), the binary carry in \(T\) stops at the first unoccupied bit. Thus \(Te_i\in E_{i+2}\), with nonzero coefficient at \(e_{i+1}\). If \(m=2^j\) and \(i<m-1\), the carry stops below bit \(j\), so \(Te_{m+i}=J_mTe_i\). Induction gives
\[
T^s e_m=J_mT^s e_0\qquad(0\le s<m).
\]
The nonzero leading coefficients also imply that \(p(T)e_0\), for \(\deg p\le k\), ranges over exactly \(E_{k+1}\).

Take \(x'=q(T)e_0+\delta e_m\) with \(m>k+\deg q\). For \(u=p(T)e_0\), we have \(p(T)x'=q(T)u+\delta J_m u\). The first summand and \(e_0\) are supported below \(m\); the translated summand is supported on \([m,m+k]\). Consequently the squared degree-\(k\) gap is exactly
\[
\min_{u\in E_{k+1}}\bigl(\|e_0-Au\|^2+t\|u\|^2\bigr),
\qquad A=q(T)|_{E_{k+1}},\quad t=|\delta|^2.
\]
The update is \(q\leftarrow q+\delta(z^m/a_j-1)\), since \((B_j-I)e_0=e_m\). For an infinite square-summable tail on fresh bits \(2^\ell\), \(\ell\ge j\), the same formula holds with **the entire tail budget** \(t=\sum_{\ell\ge j}|d_\ell|^2\): the translated intervals are pairwise disjoint, and the bounded operator \(p(T)\) preserves convergence of the partial sums.

For \(t>0\), set \(G=A^*A+tI\) and \(b=A^*e_0\). The unique minimizer is \(G^{-1}b\), and the minimum is \(1-b^*G^{-1}b\). Writing \(F(u)\) for the objective, a rational trial vector \(v\) gives the rigorous enclosure
\[
F(v)-\frac{\|A^*(Av-e_0)+tv\|^2}{t}\ \le\ \min F\ \le\ F(v).
\]
This follows from the defect identity proved in Lean below. All computed matrices were real; allowing complex trial vectors gives the same minimum, since the imaginary part contributes only nonnegative quadratic terms.

**Why the positive divergent-sum candidates fail.** Put
\[
S_h=\sum_{j<h}d_j,\quad s_h=S_h-1,\quad V_h=\sum_{j<h}d_jB_j,\quad
Q_h=V_h-s_hI.
\]
Then \(x_h=Q_he_0=e_0+\sum_{j<h}d_je_{2^j}\) converges to \(x\), whose \(e_0\) coefficient is one. The key is to bound the inverses of \(Q_h\) **uniformly in \(h\)**, not merely to establish invertibility at each stage.

The defining expansion of \(B_j\), with \(\|D\|=2,\ \|R\|=1,\ c_j\le1/4\), gives \(\|B_j\|\le2\sum_{n\ge0}4^{-n}<3\). On a bit pair \((u,v)\), the numerical-range contribution of \(D\) has modulus
\[
|\langle u+v,u-v\rangle|
 \le \tfrac12(\|u+v\|^2+\|u-v\|^2)=\|u\|^2+\|v\|^2.
\]
The carry contributes at most \(3c_j\|u\|\|v\|\). Hence the numerical radius satisfies \(w(B_j)\le1+3c_j/2\).

Since \(d_j\ge0\), \(\sum d_j>1\), and \(\sum d_jc_j<\infty\), choose \(r\) so that
\[
\alpha=S_r-1-\tfrac32\sum_{j\ge r}d_jc_j>0.
\]
Set \(N=V_r\). For \(h\ge r\), the numerical-radius estimate gives \(s_h-w(V_h-N)\ge\alpha\). Taking the inner product against \(y\) and applying Cauchy–Schwarz yields
\[
\alpha\|y\|\le\|(N-Q_h)y\|\le\|Ny\|+\|Q_hy\|.
\]
Apply this successively to \(N^iy\). Since \(NQ_h=Q_hN\), summing the resulting inequalities gives
\[
\left(1-\frac{\|N^n\|}{\alpha^n}\right)\|y\|
 \le \frac1\alpha\sum_{i<n}\frac{\|N^i\|}{\alpha^i}\,\|Q_hy\|.
\]
Here \(N\) is a polynomial in the quasinilpotent \(T\) with zero constant term: writing \(N=TL(T)\) gives \(\|N^n\|^{1/n}\le\|T^n\|^{1/n}\|L(T)\|\to0\). Fix \(n\) making the left coefficient positive. This proves \(\|y\|\le C\|Q_hy\|\) with a single \(C\) for all \(h\ge r\).

Likewise \(V_h\) is quasinilpotent and \(s_h>0\), so the Neumann series for \(Q_h^{-1}=-s_h^{-1}(I-V_h/s_h)^{-1}\) converges in operator norm. Thus \(Q_h^{-1}\) is a norm limit of polynomials in \(T\), and the preceding inequality gives \(\|Q_h^{-1}\|\le C\). In particular \(Q_h^{-1}x\in K(x)\) and
\[
\|Q_h^{-1}x-e_0\|=\|Q_h^{-1}(x-x_h)\|\le C\|x-x_h\|\longrightarrow0.
\]
Therefore \(e_0\in K(x)\); since \(e_0\) is cyclic, \(K(x)=H\).

**Quantitative certificate.** For \(d_j=2^{-\lfloor\log_2(j+1)\rfloor}\), take \(r=2\), \(N=B_0+B_1/2=B_0+2B_0^2\). Since \(\sum_{j\ge2}c_j\le4c_2/3\), one can use \(\alpha=1/2-2c_2=63/128\). For \(J(m)\) the occupied bits of \(m\), set
\[
M_m=3^{|J(m)|}2^{-\sum_{j\in J(m)}j2^j},\qquad
R_i=\alpha^{-i}\sum_{\ell=0}^i {i\choose\ell}2^\ell M_{i+\ell}.
\]
The identity \(B_0^{2^j}=2^{-j2^j}B_j\) gives \(\|B_0^m\|\le M_m\), so \(\|N^i\|/\alpha^i\le R_i\). Exact rational computation gives \(R_8\le65417/10^6\) and \(\sum_{i<8}R_i/[\alpha(1-R_8)]\le358\). Thus \(C=358\) suffices.

For \(h\ge3\), put \(k=512h\). In each monomial of \(V_h^k\), group each bit's factors into blocks of 256. Fewer than \(256h\) factors remain ungrouped, and \(B_j^{256}=256^{-256\cdot2^j}B_{j+8}\). The monomial norm is therefore at most \(3^k256^{-k/2}\). The multinomial weights sum to \(S_h^k\), and \(S_h/s_h\le2\); hence \(\|(V_h/s_h)^k\|\le(3/8)^k\). The actual polynomial operator
\[
p_h(T)=-s_h^{-1}\sum_{i<k}(V_h/s_h)^i
\]
has degree at most \((k-1)2^{h-1}\) and satisfies \(Q_hp_h(T)=I-(V_h/s_h)^k\). Coercivity gives \(\|p_h(T)\|\le358(1+2^{-k})\). For \(h=2^v-1\), the exact squared tail norm is \(\sum_{b\ge v}2^{-b}=2^{1-v}\), so
\[
\|p_h(T)x-e_0\|\le 2^{-k}+358(1+2^{-k})2^{(1-v)/2}.
\]
At \(v=23,25,29\), respectively, this certifies squared gaps below \(1/10,1/100,1/1000\) at degrees at most \(2^E-1\) with \(E=8388638,33554464,536870948\). These are upper bounds from polynomials, not extrapolations from finite sections.

**Finite Gram results.** For the infinite limit vectors, the table gives \(L\) such that the squared degree-\(k\) gap lies in \([L,L+1]/10^7\). The bounds were computed with the rational defect certificate above.

| Increments | \(k=7\) | \(k=31\) | \(k=127\) | \(k=255\) |
|---|---:|---:|---:|---:|
| \(2^{-j-1}\) | 1461181 | 1327638 | 1236376 | 1202783 |
| \(2^{-\lfloor\log_2(j+1)\rfloor}\) | 5536758 | 5239690 | 4887267 | 4833246 |

For comparison, these are the **single-fresh-bit** results, stopping the vector at bit \(h\) and taking the largest horizon allowed by disjointness. The first three entries are exact fractions; the last three give \(L\) for \([L,L+1]/10^8\).

| \(d_j\) | \(h=0\) | \(h=1\) | \(h=2\) | \(h=3\) | \(h=4\) | \(h=5\) |
|---|---:|---:|---:|---:|---:|---:|
| \(2^{-j-1}\) | \(1/5\) | \(5/21\) | \(122/791\) | 14568472 | 14560214 | 13902876 |
| \(1/((j+1)(j+2))\) | \(1/5\) | \(5/23\) | \(1153/9946\) | 7242993 | 5696592 | 5116891 |
| \(1/(j+1)\) | \(1/2\) | \(5/9\) | \(6076/10621\) | 51509457 | 47996841 | 45429974 |
| \((-1)^j/(j+1)\) | \(1/2\) | \(5/9\) | \(3484/6085\) | 37013106 | 33774442 | 29512857 |

The nonnegative sum-\(>1\) branch is dead. For sum-one increments the scalar margin \(\alpha\) cannot be positive, and for alternating harmonic increments the numerical-radius estimate cannot use the signed tail sum in place of its absolute sum. Neither failure proves a positive gap. No uniform positive Gram minimum was established.

**Compiled Lean lemmas.** These are the four auxiliary proofs, not proofs of either target. The first compiled with a deprecation warning for `ContinuousLinearMap.sub_apply`.

```lean
open Filter Topology

theorem bounded_prefix_inverses_force_zero_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e x : H) (v : ℕ → H) (S : ℕ → H →L[ℂ] H)
    (C : ℝ) (hv : Tendsto v atTop (𝓝 x))
    (hbound : ∀ n, ‖S n‖ ≤ C) (hinv : ∀ n, S n (v n) = e)
    (halg : ∀ n, S n ∈ closure (Set.range (fun p : Polynomial ℂ => Polynomial.aeval T p))) :
    e ∈ closure (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) x)) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsmall : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv) _ hsmall
  have hvN := hN N le_rfl
  rw [dist_eq_norm] at hvN
  have h₁ : ‖S N (v N - x)‖ < ε / 2 := by
    calc
      ‖S N (v N - x)‖ ≤ ‖S N‖ * ‖v N - x‖ := (S N).le_opNorm _
      _ ≤ (C + 1) * ‖v N - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hbound N]) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hvN
        nlinarith
  obtain ⟨A, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (halg N)
    (ε / (2 * (‖x‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hp
  have h₂ : ‖(S N - Polynomial.aeval T p) x‖ < ε / 2 := by
    calc
      _ ≤ ‖S N - Polynomial.aeval T p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S N - Polynomial.aeval T p‖ * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))).mp hp
        nlinarith
  refine ⟨(Polynomial.aeval T p) x, ⟨p, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← hinv N]
  calc
    _ = ‖S N (v N - x) + (S N - Polynomial.aeval T p) x‖ := by
      simp only [map_sub, ContinuousLinearMap.sub_apply, sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem commuting_coercivity_bound
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (N A : H →L[ℂ] H) (hcomm : Commute A N)
    (hstep : ∀ y : H, ‖y‖ ≤ ‖N y‖ + ‖A y‖)
    (k : ℕ) (hk : ‖N ^ k‖ ≤ 1 / 2) (x : H) :
    ‖x‖ ≤ (2 * ∑ i ∈ Finset.range k, ‖N ^ i‖) * ‖A x‖ := by
  have iter (n : ℕ) :
      ‖x‖ ≤ ‖(N ^ n) x‖ + (∑ i ∈ Finset.range n, ‖N ^ i‖) * ‖A x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : A ((N ^ n) x) = (N ^ n) (A x) :=
        congrArg (fun L : H →L[ℂ] H => L x) (hcomm.pow_right n).eq
      have hp : N ((N ^ n) x) = (N ^ (n + 1)) x := by rw [pow_succ']; rfl
      have hs := hstep ((N ^ n) x)
      rw [he, hp] at hs
      have hb := (N ^ n).le_opNorm (A x)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have ht := ((N ^ k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
  have hi := iter k
  linarith

open scoped InnerProductSpace

theorem scalar_dominates_numerical_tail {H ι : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (z : ℂ) (d : ι → ℂ) (b : ι → ℝ) (v : ι → H) (x : H)
    (hv : ∀ i ∈ s, ‖⟪x, v i⟫_ℂ‖ ≤ b i * ‖x‖ ^ 2) :
    (‖z‖ - ∑ i ∈ s, ‖d i‖ * b i) * ‖x‖ ≤
      ‖z • x + ∑ i ∈ s, d i • v i‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t := ∑ i ∈ s, d i • v i
  have ht : ‖⟪x, t⟫_ℂ‖ ≤ (∑ i ∈ s, ‖d i‖ * b i) * ‖x‖ ^ 2 := by
    dsimp [t]
    rw [inner_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [inner_smul_right, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv i hi) (norm_nonneg _)
  have he : ���x, z • x⟫_ℂ = ⟪x, z • x + t⟫_ℂ - ⟪x, t⟫_ℂ := by
    rw [inner_add_right, add_sub_cancel_right]
  have hself : ‖⟪x, z • x⟫_ℂ‖ = ‖z‖ * ‖x‖ ^ 2 := by
    rw [inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K]
    simp
  have hcs : ‖⟪x, z • x + t⟫_ℂ‖ ≤ ‖x‖ * ‖z • x + t‖ := by
    exact?
  have h := norm_sub_le ⟪x, z • x + t⟫_ℂ ⟪x, t⟫_ℂ
  rw [← he, hself] at h
  change _ ≤ ‖z • x + t‖
  apply le_of_mul_le_mul_right (a := ‖x‖) _ hpos
  nlinarith only [h, ht, hcs]

theorem fresh_gram_defect_identity
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] V) (e : V) (t : ℝ) (ht : 0 ≤ t) (v u : U) :
    let F := fun y : U => ‖A y - e‖ ^ 2 + t * ‖y‖ ^ 2
    let g := A.adjoint (A v - e) + t • v
    t * (F u - F v) + ‖g‖ ^ 2 =
      t * ‖A (u - v)‖ ^ 2 + ‖g + t • (u - v)‖ ^ 2 := by
  let w := u - v
  let r := A v - e
  let g := A.adjoint r + t • v
  change t * ((‖A u - e‖ ^ 2 + t * ‖u‖ ^ 2) -
    (‖r‖ ^ 2 + t * ‖v‖ ^ 2)) + ‖g‖ ^ 2 =
      t * ‖A w‖ ^ 2 + ‖g + t • w‖ ^ 2
  have hu : v + w = u := by dsimp [w]; abel
  have hr : r + A w = A u - e := by dsimp [r, w]; rw [map_sub]; abel
  have hadj : ⟪A.adjoint r, w⟫_ℝ = ⟪r, A w⟫_ℝ := by exact?
  have hg : ⟪g, w⟫_ℝ = ⟪r, A w⟫_ℝ + t * ⟪v, w⟫_ℝ := by
    rw [show g = A.adjoint r + t • v from rfl, inner_add_left, hadj,
      real_inner_smul_left]
  have he : ‖A u - e‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪r, A w⟫_ℝ + ‖A w‖ ^ 2 := by
    rw [← hr, norm_add_sq_real]
  have hx : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [← hu, norm_add_sq_real]
  rw [he, hx, norm_add_sq_real g (t • w), real_inner_smul_right, hg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring
```
