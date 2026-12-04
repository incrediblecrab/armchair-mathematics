REPORT:

**The compression bound is proved; neither `answer_P` nor `answer_notP` is established.** For every \(N=2^h\), the first \(h\) rows suffice to approximate the shell energy with the requested error:
\[
0\le v^\mathsf TCv-b^\mathsf T(C_{SS})^{-1}b
   \le (3/5)^{2h}\le 1/N.
\]
This holds for **every** real vector with \(|v_n|\le1\), hence for \(v_n=\mu(n)\). Turn 7 compiled the matrix compression theorem and dyadic decay lemma with no `sorry`. Turn 4 independently compiled the signed sum-of-squares formulation. The missing result is an upper bound on the **retained** energy, not on the error.

**Exact check at \(N=16\).** With \(S=\{16,17,18,19\}\), let \(Q=v^\mathsf TCv\) and \(H=b^\mathsf T(C_{SS})^{-1}b\). Rational arithmetic verified both the matrix identity below and these half-open enclosures:
\[
10^{11}Q\in[692914027,692914028),\qquad
10^{11}H\in[691607244,691607245),\qquad
10^{13}(Q-H)\in[130678375,130678376).
\]

**Why the compression works.** Write \(I=\{N,\ldots,2N-1\}\), \(t_j=N+j\), and define
\[
r_t(n)=\frac{n^2-t^2}{n^2+t^2-1},\qquad
d_j(n)=\prod_{i<j}r_{t_i}(n),\qquad
f_j(n)=d_j(n)C_{t_jn},\qquad w_j=2t_j^2-1.
\]
The one-pivot identity is
\[
C_{mn}=w_j C_{t_jm}C_{t_jn}
       +r_{t_j}(m)r_{t_j}(n)C_{mn}.
\]
Indeed, clearing denominators gives
\[
(m^2+t_j^2-1)(n^2+t_j^2-1)-(m^2-t_j^2)(n^2-t_j^2)
=(2t_j^2-1)(m^2+n^2-1).
\]
Multiplying the pivot identity by \(d_j(m)d_j(n)\) and summing over \(j<h\) telescopes. With \(F_{jn}=f_j(n)\), \(W=\operatorname{diag}(w_j)\), and \(D=\operatorname{diag}(d_h(n))\), this gives \(C=F^\mathsf TWF+DCD\). Taking all \(N\) pivots makes the residual zero, so \(C\) is positive semidefinite.

For the first \(h\) pivots, \(D\) vanishes on \(S\). The restriction \(F_S\) is upper triangular: \(d_i(t_j)=0\) for \(j<i\), while every factor in \(d_i(t_i)\) is positive. Thus \(F_S\) is invertible. Writing \(A=C_{SS}\) and \(B=C_{S,I}\) gives
\[
A=F_S^\mathsf TWF_S,\qquad B=F_S^\mathsf TWF,\qquad
B^\mathsf TA^{-1}B=F^\mathsf TWF.
\]
Consequently the retained energy is exactly a sum of \(h\) squares of signed sums, and the residual is nonnegative:
\[
H=\sum_{j<h}w_j\left(\sum_{n\in I}v_n f_j(n)\right)^2,\qquad
Q-H=(Dv)^\mathsf TC(Dv)\ge0.
\]

For \(n,t\in I\), put \(a=\max(n,t)\), \(b=\min(n,t)\). Since \(a\le2b-1\) and \(b\ge1\),
\[
2a^2+3\le 2(2b-1)^2+3\le8b^2.
\]
Rearrangement gives \(|r_t(n)|\le3/5\). Hence \(|(Dv)_n|\le(3/5)^h\). Each \(C_{mn}\le N^{-2}\), and there are \(N^2\) entries, giving \(Q-H\le(3/5)^{2h}\). Finally \(9/25\le1/2\), so this is at most \(2^{-h}\).

**What remains, and why it matters.** For the Möbius vector put
\[
R_j(N)=\sum_{N\le n<2N}\frac{\mu(n)d_j(n)}{t_j^2+n^2-1}.
\]
Because \(N^2\le w_j<8N^2\) and \(h=\log_2N\), the desired \(H\ll_\epsilon N^{-1+\epsilon}\) for every \(\epsilon>0\) is equivalent, allowing a change of \(\epsilon\), to
\[
\max_{j<h}|R_j(N)|\ll_\epsilon N^{-3/2+\epsilon}\qquad(N\ge2).
\]
One direction follows by bounding each nonnegative summand of \(H\); the other by summing the \(h\) squared bounds and absorbing \(\log N\). Even \(j=0\) needs arithmetic cancellation. For comparison, if \(v_n=1\), that first row sum is at least \(N/(5N^2)\), so its contribution to \(H\) is at least \(1/25\) for every dyadic \(N\ge2\). Thus a decaying bound on \(H\) cannot follow from \(|\mu(n)|\le1\).

The conditional transfer to the Newton block can also be made explicit on paper. For \(g_k(n)=n^{-2}(1-n^{-2})^k\), the geometric series gives \(\sum_{k\ge0}g_k(m)g_k(n)=C_{mn}\). The shell's full squared \(\ell^2\) norm is therefore \(Q\). If the missing bound holds with exponent \(0<\delta<1\), the compression theorem gives \(Q\ll_\delta N^{-1+\delta}\). On \(K\le k<2K\), split the dyadic shells at \(X=\sqrt{K/(8\log(2K))}\). For \(N<X\), all \(n<2X\), so the total absolute contribution at each \(k\) is at most \((2K)^{-2}\sum_{n\ge1}n^{-2}\). For \(N\ge X\), the triangle inequality bounds the block norm by the geometric sum \(\sum_{N\ge X,\ N\text{ dyadic}}O_\delta(N^{-(1-\delta)/2})=O_\delta(X^{-(1-\delta)/2})\). Squaring and taking \(\delta<2\epsilon\) gives the sufficient \(O_\epsilon(K^{-1/2+\epsilon})\) block estimate. This makes the reduction useful, but supplies no estimate for \(R_j(N)\).

**Compiled Lean text.** The two concluding lemmas from turn 7 are below, with their helper definitions and proofs exactly as in that turn's successful block.

```lean
theorem nmShell_matrix_compression_error {N h : ℕ} (hN : 1 ≤ N) (hh : h ≤ N)
    (v : Fin N → ℝ) (hv : ∀ n, |v n| ≤ 1) :
    let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (N+m.val) (N+n.val)
    let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
    let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
    let b (i : Fin h) := ∑ n, K (s i) n * v n
    0 ≤ nmShellQuad K v - nmShellQuad A⁻¹ b ∧
      nmShellQuad K v - nmShellQuad A⁻¹ b ≤ (3/5 : ℝ)^(2*h) := by
  let z (m : Fin N) := N+m.val
  let K : Matrix (Fin N) (Fin N) ℝ := fun m n => nmShellKernel (z m) (z n)
  let s : Fin h → Fin N := fun i => ⟨i.val, i.isLt.trans_le hh⟩
  let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
  let B : Matrix (Fin h) (Fin N) ℝ := fun i n => K (s i) n
  let b (i : Fin h) := ∑ n, B i n * v n
  let d (m : Fin N) := nmShellTaper N h (z m)
  let u (m : Fin N) := v m * d m
  have hmem (m : Fin N) : z m ∈ Finset.Ico N (2*N) := by
    have H := m.isLt
    dsimp only [z]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hz (m : Fin N) : 1 ≤ z m := hN.trans (Finset.mem_Ico.mp (hmem m)).1
  have hproj := (nmShell_projection hN hh).2
  change B.transpose * A⁻¹ * B = (fun m n => K m n - d m * d n * K m n) at hproj
  have hre : nmShellQuad K v - nmShellQuad A⁻¹ b = nmShellQuad K u := by
    have hc := nmShell_quad_factor A⁻¹ B v
    change nmShellQuad A⁻¹ b = nmShellQuad (B.transpose * A⁻¹ * B) v at hc
    rw [hc, hproj]
    unfold nmShellQuad
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [u]
    ring
  change 0 ≤ nmShellQuad K v - nmShellQuad A⁻¹ b ∧
    nmShellQuad K v - nmShellQuad A⁻¹ b ≤ _
  rw [hre]
  constructor
  · let f (i m : Fin N) := nmShellTaper N i.val (z m) * nmShellKernel (z i) (z m)
    let w (i : Fin N) := 2*(z i : ℝ)^2 - 1
    have hex : K = (fun m n => ∑ i, w i * f i m * f i n) := by
      funext m n
      have H := nmShellKernel_split N N (z m) (z n) hN (hz m) (hz n)
      simpa only [K, f, w, z, nmShellTaper_zero_at N m.val N m.isLt, zero_mul, add_zero] using H
    rw [hex]
    apply nmShell_gram_nonneg
    intro i
    dsimp only [w]
    linarith only [nmShellDen_pos (hz i) (hz i)]
  · let a : ℝ := (3/5)^h
    have ha : 0 ≤ a := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/5) h
    have hu (m : Fin N) : |u m| ≤ a := by
      change |v m * d m| ≤ a
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hv m) (nmShellTaper_bound hN (hmem m) h hh)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < (N : ℝ) := by linarith
    have lower (m : Fin N) : (N : ℝ) ≤ z m := by exact_mod_cast (Finset.mem_Ico.mp (hmem m)).1
    have term (m n : Fin N) : u m * u n * K m n ≤ a^2 / (N : ℝ)^2 := by
      have hd : (N : ℝ)^2 ≤ (z m : ℝ)^2 + (z n : ℝ)^2 - 1 := by
        linarith only [pow_le_pow_left₀ hpos.le (lower m) 2,
          show (1 : ℝ) ≤ (z n : ℝ)^2 from one_le_pow₀ (hN'.trans (lower n))]
      have hp : u m * u n ≤ a^2 := calc
        _ ≤ |u m * u n| := le_abs_self _
        _ = |u m| * |u n| := abs_mul _ _
        _ ≤ a*a := mul_le_mul (hu m) (hu n) (abs_nonneg _) ha
        _ = _ := (pow_two _).symm
      exact (div_le_div_of_nonneg_right hp ((sq_nonneg _).trans hd)).trans
        (div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos hpos 2) hd)
    calc
      nmShellQuad K u ≤ ∑ _m : Fin N, ∑ _n : Fin N, a^2 / (N : ℝ)^2 :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => term m n))
      _ = a^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hpos.ne'] <;> ring
      _ = _ := by dsimp only [a]; rw [← pow_mul, Nat.mul_comm h 2]

theorem nmShell_dyadic_decay (h : ℕ) : (3/5 : ℝ)^(2*h) ≤ 1 / ((2^h : ℕ) : ℝ) := by
  simpa only [pow_mul, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (3/5)^2)
      (by norm_num : (3/5 : ℝ)^2 ≤ 1/2) h
```
