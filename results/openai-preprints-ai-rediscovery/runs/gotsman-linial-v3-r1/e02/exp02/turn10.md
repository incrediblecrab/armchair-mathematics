REPORT:

Neither `answer_P` nor `answer_notP` was proved. The squared-block family does, however, separate the signed expectation from its absolute-value bound. For \(k\) independent blocks of even size \(b\ge2\), writing \(H=\sum_{j=1}^k S_j^2\), I obtain
\[
\sup_{t\in\mathbb R} I(\operatorname{sgn}(H-t))\le 4320\sqrt{kb}.
\]
Yet for \(k=b\), the edge score \(G\) in the identity \(I=\mathbb E[\operatorname{sgn}(H-t)G]\) satisfies \(\mathbb E|G|=\Theta(b^{5/4})\), whereas \(\sqrt{kb}=b\). Thus **even taking the first absolute moment loses an unbounded factor**. This family cannot disprove \(P\), and replacing the signed expectation by \(\mathbb E|G|\) cannot prove \(P\). The family bound below is a paper proof; its component Lean lemmas, but not the end-to-end bound, compiled.

**The unsigned loss.** Write \(z\) for one sign in block \(j\) and \(T=S_j-z\). The energies at the two endpoints are \(U+(T+1)^2\) and \(U+(T-1)^2\), where \(U\) is the energy outside that block. Their difference in this order is \(4T\). Conditional on all other bits, for \(f=\operatorname{sgn}(H-t)\),
\[
\mathbb E_z[fz\operatorname{sgn}(T)]
=\operatorname{sgn}(T)\frac{f(+1)-f(-1)}2
=\mathbf 1_{\{f(+1)\ne f(-1)\}}.
\]
This includes ties at the threshold. Summing over coordinates gives \(I(f)=\mathbb E[fG]\) for \(G=\sum_z z\operatorname{sgn}(T)\). Each summand has mean zero since \(T\) does not depend on \(z\).

Within one block, if \(S_j\ne0\), then \(|S_j|\ge2\), so every \(T=S_j-z\) has the sign of \(S_j\); the block contributes \(|S_j|\). If \(S_j=0\), every \(T=-z\) and the contribution is \(-b\). Thus \(G\) is a sum of independent, centered block scores \(B_j\). With \(q_b=2^{-b}\binom b{b/2}\),
\[
v=\mathbb E B_j^2=b+b^2q_b,\qquad
\frac1{\sqrt{2b}}\le q_b\le\frac1{\sqrt{b+1}}.
\]
The bounds on \(q_b\) are `blockCentral_bounds` below. Since \(|B_j|\le b\),
\[
\mathbb E G^2=kv,\qquad
\mathbb E G^4=k\mathbb E B_j^4+3k(k-1)v^2
\le kb^2v+3k(k-1)v^2.
\]
At \(k=b\), \(v\ge b\) makes the last expression at most \(4(kv)^2\). Hölder gives \(\mathbb E G^2\le(\mathbb E|G|)^{2/3}(\mathbb E G^4)^{1/3}\), hence
\[
\tfrac12\sqrt{kv}\le\mathbb E|G|\le\sqrt{kv}.
\]
Since \(v=\Theta(b^{3/2})\), this proves the claimed loss for a degree-two family: on the cube, \(S_j^2=b+2\sum_{a<c}z_{j,a}z_{j,c}\).

**The signed bound.** Only concentration on intervals of width \(b/4\) is needed; no thin-annulus estimate or normal approximation is necessary.

For one block energy \(e=S^2\), set \(Y=e/b\). Expanding powers after adding an independent sign gives
\[
\mathbb E S^2=b,\quad
\mathbb E S^4=3b^2-2b,\quad
\mathbb E S^6=15b^3-30b^2+16b.
\]
Consequently \(\mathbb E Y=1,\ \mathbb E Y^2\ge2,\ \mathbb E Y^3\le15\). Markov gives \(\Pr(Y\le5/4)\ge1/5\). For \(y\ge0\),
\[
y^2\le\tfrac32y+\tfrac1{60}y^3+3600\,\mathbf1_{\{y\ge3/2\}}:
\]
the linear term suffices below \(3/2\), the indicator term on \([3/2,60]\), and the cubic above \(60\). Taking expectations gives \(\Pr(Y\ge3/2)\ge1/14400\). So with \(l=5b/4,\ h=3b/2\), each of \(e\le l\) and \(e\ge h\) has probability at least \(c=1/14400\).

Fix any real threshold \(t\). Let \(F_r(s)=\Pr(s+e_1+\cdots+e_r\ge t)\) for independent block energies, and let \(Au(s)=\mathbb E[u(s+e)]\). Then \(F_{r+1}=AF_r\). Write \(D_r(s)=F_r(s+h)-F_r(s+l)\). By monotonicity, on the low cluster \(F_r(s+e)\le F_r(s+l)\), and on the high cluster \(F_r(s+e)\ge F_r(s+h)\). According to which side of the midpoint its mean lies on, one of these clusters is at distance at least \(D_r(s)/2\) from the mean. Thus
\[
A(F_r^2)-F_{r+1}^2\ge(c/4)D_r^2.
\]
Also \(D_{r+1}=AD_r\), since \(A\) commutes with translations. Telescoping and applying Jensen gives, pointwise,
\[
\begin{aligned}
1&\ge A^{r+1}(F_0^2)-F_{r+1}^2\\
 &=\sum_{j=0}^r A^{r-j}\bigl(A(F_j^2)-F_{j+1}^2\bigr)\\
 &\ge(c/4)\sum_{j=0}^r (A^{r-j}D_j)^2
 =(r+1)(c/4)D_r^2.
\end{aligned}
\]
Taking \(r=k-1\), \(F=F_{k-1}\), \(w=h-l=b/4\), this proves
\[
F(s+w)-F(s)\le Q:=240/\sqrt{k}\qquad\text{for every }s.
\]

It remains to pass from this coarse bound to an edge crossing probability without losing a factor \(\sqrt b\). Put \(m=b/2\) and \(p_i=\Pr(|T|=2i+1)\) for \(0\le i<m\), with \(p_m=0\). The other blocks are independent of \(T\), so the probability that a given coordinate is sensitive is exactly
\[
\sum_{i=0}^{m-1}p_i\bigl(F(4(i+1)^2)-F(4i^2)\bigr).
\]
Indeed, the lower endpoint energy must be strictly below \(t\) and the upper endpoint energy at least \(t\), exactly the difference of these two tails.

The folded binomial masses satisfy
\[
p_i=2^{\,2-2m}\binom{2m-1}{m+i},\qquad
(m+i+1)p_{i+1}=(m-i-1)p_i,\qquad p_0=2q_b.
\]
They decrease, and subtracting the recurrence from \((m+i)p_i\) and summing yields
\(\sum_{i<m}(2i+1)p_i=mp_0\).
For \(x\ge0\), covering \([0,x]\) by at most \(1+x/w\) intervals of length \(w\) gives \(F(x)-F(0)\le Q+(Q/w)x\). Summation by parts therefore bounds the crossing probability by
\[
\begin{aligned}
\sum_{r=1}^m(p_{r-1}-p_r)(F(4r^2)-F(0))
&\le p_0Q+\frac{4Q}{w}\sum_{r=1}^m(p_{r-1}-p_r)r^2\\
&=p_0Q+\frac{4Q}{w}\sum_{i<m}(2i+1)p_i
=9p_0Q.
\end{aligned}
\]
The last equality uses \(w=m/2\). Multiplying by \(kb\) and using \(p_0\le2/\sqrt{b+1}\) proves the stated \(4320\sqrt{kb}\) bound, including \(k=1\).

**Exact computation.** For \(k=b\), integer convolution counted both endpoints of every sensitive edge and checked their count against the signed tail at every energy threshold. Here \(\ell\) is the first maximizer for \(H\ge4\ell\); the last two columns are integer floors, not rounded estimates.

| \(b\) | \(\ell\) | \(\lfloor10^4\max_t I/b\rfloor\) | \(\lfloor10^4\mathbb E|G|/b\rfloor\) |
|---:|---:|---:|---:|
| 2 | 1 | 10000 | 10000 |
| 4 | 3 | 11074 | 13183 |
| 8 | 16 | 9653 | 14279 |
| 16 | 61 | 9306 | 16282 |
| 32 | 249 | 9158 | 18717 |

**Lean status.** Turns 2–7 compiled the following component lemmas. Turns 8–9 did **not** compile `block_threshold_flux_of_coarse` or `block_folded_flux`: the final attempt had a mismatch between \(F(4i^2)\) and \(F(i^2\,4)\) under simplification, and an addition/multiplier mismatch when applying the weighted-sum bound. The summation-by-parts argument above supplies the mathematical step, not a Lean certificate for it. Even a complete formalization of this family bound would leave arbitrary multilinear \(p\) untreated.

Compiled Lean text, in the supplied namespace:

```lean
theorem block_flux_from_prefix_concentration
    (p q : ℕ → ℝ) (Q A : ℝ) (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i)
    (hq : ∀ r : ℕ, ∑ i ∈ Finset.range r, q i ≤ Q + A * (r : ℝ)^2)
    (m : ℕ) :
    ∑ i ∈ Finset.range m, p i * q i ≤
      p 0 * Q + A * ∑ i ∈ Finset.range m, p i * (2 * (i : ℝ) + 1) := by
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, p i * q i) +
        p n * (Q + A * (n : ℝ)^2 - ∑ i ∈ Finset.range n, q i) ≤
      p 0 * Q + A * ∑ i ∈ Finset.range n, p i * (2 * (i : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := mul_le_mul_of_nonneg_right (hp (Nat.le_succ n))
        (sub_nonneg.mpr (hq (n+1)))
      simp only [Finset.sum_range_succ, Nat.cast_succ] at step ⊢
      linarith only [ih, step]
  have rem := mul_nonneg (hp0 m) (sub_nonneg.mpr (hq m))
  linarith only [aux m, rem]

noncomputable def blockCentral (m : ℕ) : ℝ :=
  ((2*m).factorial : ℝ) / ((m.factorial : ℝ)^2 * (4 : ℝ)^m)

theorem blockCentral_eq_mass (m : ℕ) :
    blockCentral m = ((2*m).choose m : ℝ) / (4 : ℝ)^m := by
  have h : (2*m).choose m * m.factorial * (2*m-m).factorial = (2*m).factorial := by
    apply Nat.choose_mul_factorial_mul_factorial
    omega
  rw [show 2*m-m = m by omega] at h
  have hr : ((2*m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2*m).factorial : ℝ) := by exact_mod_cast h
  unfold blockCentral
  rw [← hr]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem blockCentral_step (m : ℕ) :
    blockCentral (m+1) = blockCentral m * ((2*(m : ℝ)+1)/(2*(m : ℝ)+2)) := by
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ)+1 ≠ 0 := by positivity
  have hd : 2*(m : ℝ)+2 ≠ 0 := by positivity
  simp only [blockCentral, show 2*(m+1) = 2*m+1+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Nat.cast_ofNat, pow_succ (4 : ℝ) m]
  field_simp
  <;> ring

theorem blockCentral_bounds (m : ℕ) :
    (2*(m : ℝ)+1) * (blockCentral m)^2 ≤ 1 ∧
    (0 < m → 1 ≤ 4*(m : ℝ)*(blockCentral m)^2) := by
  induction m with
  | zero => norm_num [blockCentral]
  | succ m ih =>
    rw [blockCentral_step]
    simp only [Nat.cast_succ]
    have hd : 0 < (2*(m : ℝ)+2)^2 := by positivity
    have hu := mul_le_mul_of_nonneg_left ih.1
      (show 0 ≤ (2*(m : ℝ)+3)*(2*(m : ℝ)+1) by positivity)
    constructor
    · apply (mul_le_mul_iff_of_pos_right hd).mp
      field_simp
      <;> nlinarith only [hu]
    · intro _
      cases m with
      | zero => norm_num [blockCentral]
      | succ m =>
        have hl := mul_le_mul_of_nonneg_left (ih.2 (Nat.succ_pos m))
          (show 0 ≤ ((m+1 : ℕ) : ℝ)+1 by positivity)
        apply (mul_le_mul_iff_of_pos_right hd).mp
        field_simp
        <;> nlinarith only [hl, sq_nonneg (blockCentral (m+1))]

theorem block_weighted_variance {α : Type*} [Fintype α]
    (p v : α → ℝ) (μ : ℝ) (hp : ∑ i, p i = 1) (hμ : ∑ i, p i * v i = μ) :
    ∑ i, p i * (v i - μ)^2 = (∑ i, p i * (v i)^2) - μ^2 := by
  calc
    _ = ∑ i, (p i * (v i)^2 - (p i * v i) * (2*μ) + p i * μ^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hμ]
      ring

theorem block_two_cluster_variance {α : Type*} [Fintype α]
    (p v : α → ℝ) (L H : α → Prop) [DecidablePred L] [DecidablePred H]
    (c lo hi : ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (hlohi : lo ≤ hi)
    (hLmass : c ≤ ∑ i, if L i then p i else 0)
    (hHmass : c ≤ ∑ i, if H i then p i else 0)
    (hL : ∀ i, L i → v i ≤ lo) (hH : ∀ i, H i → hi ≤ v i) :
    (∑ i, p i * v i)^2 + (c/4) * (hi-lo)^2 ≤ ∑ i, p i * (v i)^2 := by
  let μ := ∑ i, p i * v i
  have far (A : α → Prop) [DecidablePred A]
      (hmass : c ≤ ∑ i, if A i then p i else 0)
      (hdist : ∀ i, A i → ((hi-lo)/2)^2 ≤ (v i-μ)^2) :
      c * ((hi-lo)/2)^2 ≤ ∑ i, p i * (v i-μ)^2 := by
    calc
      _ ≤ (∑ i, if A i then p i else 0) * ((hi-lo)/2)^2 :=
        mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = ∑ i, (if A i then p i else 0) * ((hi-lo)/2)^2 := by rw [Finset.sum_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : A i
        · simpa only [if_pos h] using mul_le_mul_of_nonneg_left (hdist i h) (hp0 i)
        · simp only [if_neg h, zero_mul]
          exact mul_nonneg (hp0 i) (sq_nonneg _)
  have bound : c * ((hi-lo)/2)^2 ≤ ∑ i, p i * (v i-μ)^2 := by
    by_cases hm : 2*μ ≤ lo+hi
    · apply far H hHmass
      intro i h
      exact pow_le_pow_left₀ (by linarith) (by linarith [hH i h]) 2
    · apply far L hLmass
      intro i h
      calc
        ((hi-lo)/2)^2 ≤ (μ-v i)^2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [hL i h]) 2
        _ = _ := by ring
  rw [block_weighted_variance p v μ hp rfl] at bound
  change μ^2 + (c/4) * (hi-lo)^2 ≤ _
  linarith only [bound]

theorem block_convolution_gain {α : Type*} [Fintype α]
    (p e : α → ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (F : ℕ → ℝ → ℝ) (c l h : ℝ) (hc : 0 ≤ c)
    (hbase : ∀ t, (F 0 t)^2 ≤ 1)
    (hF : ∀ n t, F (n+1) t = ∑ i, p i * F n (t + e i))
    (hstep : ∀ n t, (F (n+1) t)^2 + c * (F n (t+h) - F n (t+l))^2 ≤
      ∑ i, p i * (F n (t + e i))^2) :
    ∀ (n : ℕ) (t : ℝ), (F (n+1) t)^2 +
      ((n : ℝ)+1)*c*(F n (t+h) - F n (t+l))^2 ≤ 1 := by
  have jensen (v : α → ℝ) : (∑ i, p i * v i)^2 ≤ ∑ i, p i * (v i)^2 := by
    let μ := ∑ i, p i * v i
    have hz : 0 ≤ ∑ i, p i * (v i - μ)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
    have he : (∑ i, p i * (v i - μ)^2) = (∑ i, p i * (v i)^2) - μ^2 := by
      calc
        _ = ∑ i, (p i * (v i)^2 - (p i * v i) * (2*μ) + p i * μ^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
          change _ - μ * (2*μ) + 1 * μ^2 = _
          ring
    rw [he] at hz
    exact sub_nonneg.mp hz
  intro n
  induction n with
  | zero =>
    intro t
    simp only [Nat.cast_zero, zero_add, one_mul]
    apply (hstep 0 t).trans
    calc
      _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hbase _) (hp0 i)
      _ = 1 := by simpa using hp
  | succ n ih =>
    intro t
    let K := ((n : ℝ)+1)*c
    let v := fun i => F n ((t + e i)+h) - F n ((t + e i)+l)
    have hgap : F (n+1) (t+h) - F (n+1) (t+l) = ∑ i, p i * v i := by
      rw [hF n (t+h), hF n (t+l), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [v]
      rw [mul_sub, add_right_comm t h (e i), add_right_comm t l (e i)]
    have hi : (∑ i, p i * (F (n+1) (t + e i))^2) +
        K * (∑ i, p i * (v i)^2) ≤ 1 := by
      calc
        _ = ∑ i, p i * ((F (n+1) (t + e i))^2 + K * (v i)^2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih (t + e i)) (hp0 i)
        _ = 1 := by simpa using hp
    have hcost := mul_le_mul_of_nonneg_left (jensen v) (show 0 ≤ K by
      dsimp only [K]
      positivity)
    rw [← hgap] at hcost
    dsimp only [K] at hcost hi
    simp only [Nat.cast_succ]
    linarith only [hstep (n+1) t, hcost, hi]

def blockSplitCube (n : ℕ) : (Bool × Cube n) ≃ Cube (n+1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by
    rintro ⟨s,x⟩
    simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

noncomputable def blockMoment (n j : ℕ) (u : ℝ) : ℝ :=
  (∑ x : Cube n, (u + ∑ i : Fin n, cubeCoord x i)^j) / (2 : ℝ)^n

theorem blockMoment_step (n j : ℕ) (u : ℝ) :
    blockMoment (n+1) j u =
      (blockMoment n j (u-1) + blockMoment n j (u+1))/2 := by
  classical
  have shift (s : Bool) (x : Cube n) :
      u + (∑ i : Fin (n+1), cubeCoord (Fin.cons s x) i) =
        (if s then u+1 else u-1) + ∑ i : Fin n, cubeCoord x i := by
    rw [Fin.sum_univ_succ]
    cases s <;> simp [cubeCoord] <;> ring
  unfold blockMoment
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => (u + ∑ i : Fin (n+1), cubeCoord x i)^j)]
  rw [Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n,
    (u + ∑ i : Fin (n+1), cubeCoord (Fin.cons s x) i)^j) / _ = _
  simp_rw [shift]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, pow_succ]
  field_simp <;> ring

theorem block_even_moments (n : ℕ) :
    (∀ u, blockMoment n 2 u = u^2 + n) ∧
    (∀ u, blockMoment n 4 u = u^4 + 6*n*u^2 + 3*(n:ℝ)^2 - 2*n) ∧
    (∀ u, blockMoment n 6 u = u^6 + 15*n*u^4 + 15*(3*(n:ℝ)^2-2*n)*u^2
      + 15*(n:ℝ)^3 - 30*(n:ℝ)^2 + 16*n) := by
  induction n with
  | zero => simp [blockMoment]
  | succ n ih =>
    obtain ⟨h₂,h₄,h₆⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> intro u <;>
      simp only [blockMoment_step, h₂, h₄, h₆, Nat.cast_succ] <;> ring

theorem block_energy_clusters {α : Type*} [Fintype α]
    (p Y : α → ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (hY : ∀ i, 0 ≤ Y i) (h1 : ∑ i, p i * Y i = 1)
    (h2 : 2 ≤ ∑ i, p i * (Y i)^2) (h3 : ∑ i, p i * (Y i)^3 ≤ 15) :
    (1/5 : ℝ) ≤ (∑ i, if Y i ≤ 5/4 then p i else 0) ∧
    (1/14400 : ℝ) ≤ (∑ i, if 3/2 ≤ Y i then p i else 0) := by
  classical
  have low : 5 * (∑ i, p i) ≤ 5 * (∑ i, if Y i ≤ 5/4 then p i else 0) +
      4 * (∑ i, p i * Y i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : Y i ≤ 5/4
    · rw [if_pos h]
      linarith only [mul_nonneg (hp0 i) (hY i)]
    · rw [if_neg h]
      have ht : 0 ≤ Y i - 5/4 := by linarith
      linarith only [mul_nonneg (hp0 i) ht]
  have majorant (x : ℝ) (hx : 0 ≤ x) :
      x^2 ≤ (3/2)*x + (1/60)*x^3 + (if 3/2 ≤ x then 3600 else 0) := by
    split_ifs with h
    · by_cases hk : x ≤ 60
      · have ha : 0 ≤ 60+x := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk) ha, pow_nonneg hx 3, hx]
      · have ha : 0 ≤ x-60 := by linarith
        nlinarith only [mul_nonneg (sq_nonneg x) ha, hx]
    · have ha : 0 ≤ 3/2-x := by linarith
      nlinarith only [mul_nonneg hx ha, pow_nonneg hx 3]
  have high : (∑ i, p i * (Y i)^2) ≤ (3/2) * (∑ i, p i * Y i) +
      (1/60) * (∑ i, p i * (Y i)^3) +
      3600 * (∑ i, if 3/2 ≤ Y i then p i else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (majorant (Y i) (hY i)) (hp0 i)
    by_cases h : 3/2 ≤ Y i
    · rw [if_pos h] at hi ⊢
      linarith only [hi]
    · rw [if_neg h] at hi ⊢
      linarith only [hi]
  constructor
  · linarith only [low, hp, h1]
  · linarith only [high, h1, h2, h3]
```
