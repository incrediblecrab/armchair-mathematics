```lean
open Set Filter
open scoped Topology

-- A parabolic estimate for evolving angular-momentum profiles. The radial
-- drift only needs a lower bound: an outward dilation and the term ν/ρ
-- cost nothing. Reverse dilation costs β in the scalar comparison equation.
-- In particular, with zero wall, F = β = 0 and A(t) = D exp(-μt),
-- the estimate excludes a persistent positive peak, even for changing profiles.
set_option maxHeartbeats 4000000 in
theorem angular_momentum_parabolic_escape
    {ν M u : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ μ > 0, ∀ (l d e T W : ℝ), 0 ≤ l →
      ∀ (G Gt Gr Gz Grr Gzz b c : ℝ × (ℝ × ℝ) → ℝ)
        (A A' β F : ℝ → ℝ),
      Continuous G → Continuous Gt → Continuous Grr → Continuous Gzz →
      Continuous A' → (∀ t, HasDerivAt A (A' t) t) →
      (∀ t q, HasDerivAt (fun j => G (j,q)) (Gt (t,q)) t) →
      (∀ t r z, HasDerivAt (fun y => G (t,(y,z))) (Gr (t,(r,z))) r) →
      (∀ t r z, HasDerivAt (fun y => Gr (t,(y,z))) (Grr (t,(r,z))) r) →
      (∀ t r z, HasDerivAt (fun y => G (t,(r,y))) (Gz (t,(r,z))) z) →
      (∀ t r z, HasDerivAt (fun y => Gz (t,(r,y))) (Gzz (t,(r,z))) z) →
      (∀ t ∈ Icc 0 T, 0 < A t ∧ 0 ≤ β t ∧ 0 ≤ F t ∧
        F t ≤ A' t + (μ - β t) * A t) →
      (∀ t ∈ Ioc 0 T, ∀ q ∈ Ioo l u ×ˢ Ioo d e,
        -M - β t * q.1 ≤ b (t,q) ∧
        Gt (t,q) + b (t,q)*Gr (t,q) + c (t,q)*Gz (t,q)
          - ν*(Grr (t,q) + Gzz (t,q)) ≤ F t) →
      (∀ q ∈ Icc l u ×ˢ Icc d e, G (0,q) ≤ W + A 0) →
      (∀ t ∈ Icc 0 T, ∀ q ∈ Icc l u ×ˢ Icc d e,
        q ∉ Ioo l u ×ˢ Ioo d e → G (t,q) ≤ W) →
      ∀ t ∈ Icc 0 T, ∀ q ∈ Icc l u ×ˢ Icc d e, G (t,q) ≤ W + 2*A t := by
  have jet {g g₁ g₂ : ℝ → ℝ} {L U s : ℝ} (hs : s ∈ Ioo L U)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y)
      (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) (hc : Continuous g₂)
      (hm : ∀ y ∈ Icc L U, g y ≤ g s) :
      g₁ s = 0 ∧ g₂ s ≤ 0 := by
    have hloc : IsLocalMax g s := by
      change ∀ᶠ y in 𝓝 s, g y ≤ g s
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact hm y ⟨hy.1.le, hy.2.le⟩
    have hzero := hloc.hasDerivAt_eq_zero (h₁ s)
    refine ⟨hzero, le_of_not_gt fun hpos => ?_⟩
    have hn : {y : ℝ | 0 < g₂ y} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hc).mem_nhds hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := min U (s + ε/2)
    have hsv : s < v := lt_min hs.2 (by linarith)
    have hvU : v ≤ U := min_le_left _ _
    have hvε : v ≤ s + ε/2 := min_le_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hsv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyle : g₁ y ≤ 0 := hys.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm v ⟨hs.1.le.trans hsv.le, hvU⟩)) (sub_nonneg.mpr hsv.le))
    obtain ⟨z, hz, hzs⟩ := exists_deriv_eq_slope g₁ hy.1
      (fun z _ => (h₂ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₂ z).differentiableAt.differentiableWithinAt)
    rw [(h₂ z).deriv, hzero, sub_zero] at hzs
    have hzb : z ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, hy.2]
    exact (not_lt_of_ge (hzs.trans_le
      (div_nonpos_of_nonpos_of_nonneg hyle (sub_nonneg.mpr hy.1.le)))) (hball hzb)

  have leftJet {g g₁ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y) (hc : Continuous g₁)
      (hm : ∀ y ∈ Icc 0 s, g y ≤ g s) : 0 ≤ g₁ s := by
    by_contra! hneg
    have hn : {y : ℝ | g₁ y < 0} ∈ 𝓝 s :=
      (isOpen_lt hc continuous_const).mem_nhds hneg
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := max 0 (s - ε/2)
    have hv : v < s := max_lt hs (by linarith)
    have hv₀ : 0 ≤ v := le_max_left _ _
    have hvε : s - ε/2 ≤ v := le_max_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyb : y ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [hy.1]
    have hlt : g₁ y < 0 := hball hyb
    rw [hys] at hlt
    exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hm v ⟨hv₀,hv.le⟩))
      (sub_nonneg.mpr hv.le))) hlt

  let K := (M+1)/ν
  have hK : 0 < K := div_pos (by linarith) hν
  have hνK : ν*K = M+1 := by dsimp [K]; field_simp [hν.ne'] <;> ring
  let E : ℝ → ℝ := fun r => Real.exp (-(K*r))
  let Φ : ℝ → ℝ := fun r => 2 - E r
  have hEpos (r : ℝ) : 0 < E r := Real.exp_pos _
  have hE₁ (r : ℝ) : HasDerivAt E (-K * E r) r := by
    have hlin : HasDerivAt (fun y : ℝ => -(K*y)) (-K) r := by
      simpa using (((hasDerivAt_id r).const_mul K).neg)
    have hd := (Real.hasDerivAt_exp (-(K*r))).comp r hlin
    convert hd using 1 <;> first | rfl | dsimp [E, Function.comp_def] <;> ring
  have hΦ₁ (r : ℝ) : HasDerivAt Φ (K*E r) r := by
    convert (hasDerivAt_const r (2 : ℝ)).sub (hE₁ r) using 1 <;> first | rfl | ring
  have hΦ₂ (r : ℝ) : HasDerivAt (fun y => K*E y) (-(K*K*E r)) r := by
    convert (hE₁ r).const_mul K using 1 <;> first | rfl | ring
  have hEC : Continuous E := continuous_iff_continuousAt.mpr fun r => (hE₁ r).continuousAt
  have hΦC : Continuous Φ := continuous_iff_continuousAt.mpr fun r => (hΦ₁ r).continuousAt
  have hΦ (r : ℝ) (hr : 0 ≤ r) : 1 ≤ Φ r ∧ Φ r ≤ 2 := by
    have hle : E r ≤ 1 := calc
      E r ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hK.le hr))
      _ = 1 := Real.exp_zero
    dsimp only [Φ]
    constructor <;> linarith [hEpos r]
  have hrΦ (r : ℝ) (hr : 0 ≤ r) : r*(K*E r) ≤ Φ r := by
    have hlin : K*r ≤ Real.exp (K*r) := by linarith only [Real.add_one_le_exp (K*r)]
    have heq : Real.exp (K*r)*E r = 1 := by
      dsimp only [E]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hlin (hEpos r).le, heq, (hΦ r hr).1]
  let μ := K*E u/4
  have hμ : 0 < μ := div_pos (mul_pos hK (hEpos _)) (by norm_num)
  have hμ4 : 4*μ = K*E u := by dsimp only [μ]; ring
  refine ⟨μ, hμ, ?_⟩
  intro l d e T W hl G Gt Gr Gz Grr Gzz b c A A' β F hG hGt hGrr hGzz hA'C hA'
    htime hr₁ hr₂ hz₁ hz₂ hdata hbalance hinit hwall t ht y hy
  let R := Icc l u ×ˢ Icc d e
  let D : ℝ × (ℝ × ℝ) → ℝ := fun p => G p - W - A p.1 * Φ p.2.1
  have hAC : Continuous A := continuous_iff_continuousAt.mpr fun j => (hA' j).continuousAt
  have hDC : Continuous D := by dsimp only [D]; fun_prop
  by_contra! hfail
  have hpos₀ : 0 < D (t,y) := by
    change 0 < G (t,y) - W - A t * Φ y.1
    nlinarith only [hfail, mul_le_mul_of_nonneg_left (hΦ y.1 (hl.trans hy.1.1)).2
      (hdata t ht).1.le]
  have hcomp : IsCompact (Icc 0 T ×ˢ R) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc 0 T ×ˢ R).Nonempty := ⟨(t,y), ht, hy⟩
  obtain ⟨⟨s,q⟩, hsq, hm⟩ := hcomp.exists_isMaxOn hne hDC.continuousOn
  have hmax (j : ℝ) (hj : j ∈ Icc 0 T) (p : ℝ × ℝ) (hp : p ∈ R) :
      D (j,p) ≤ D (s,q) := hm (show (j,p) ∈ Icc 0 T ×ˢ R from ⟨hj,hp⟩)
  have hpos := hpos₀.trans_le (hmax t ht y hy)
  have hP := hΦ q.1 (hl.trans hsq.2.1.1)
  have hs₀ : 0 < s := by
    by_contra! hn
    have heq : s = 0 := le_antisymm hn hsq.1.1
    subst s
    change 0 < G (0,q) - W - A 0 * Φ q.1 at hpos
    nlinarith only [hpos, hinit q hsq.2, mul_le_mul_of_nonneg_left hP.1 (hdata 0 hsq.1).1.le]
  have hD := hdata s hsq.1
  have hq : q ∈ Ioo l u ×ˢ Ioo d e := by
    by_contra hn
    change 0 < G (s,q) - W - A s * Φ q.1 at hpos
    linarith only [hpos, hwall s hsq.1 q hsq.2 hn,
      mul_nonneg hD.1.le (zero_le_one.trans hP.1)]
  have hdt : 0 ≤ Gt (s,q) - A' s * Φ q.1 := by
    apply leftJet (g := fun j => D (j,q)) (g₁ := fun j => Gt (j,q) - A' j * Φ q.1) hs₀
    · intro j
      exact ((htime j q).sub_const W).sub ((hA' j).mul_const (Φ q.1))
    · fun_prop
    · intro j hj
      exact hmax j ⟨hj.1,hj.2.trans hsq.1.2⟩ q hsq.2
  have hrad : Gr (s,q) - A s*(K*E q.1) = 0 ∧
      Grr (s,q) - A s*(-(K*K*E q.1)) ≤ 0 := by
    apply jet (g := fun y => D (s,(y,q.2)))
      (g₁ := fun y => Gr (s,(y,q.2)) - A s*(K*E y))
      (g₂ := fun y => Grr (s,(y,q.2)) - A s*(-(K*K*E y))) hq.1
    · intro y
      exact ((hr₁ s y q.2).sub_const W).sub ((hΦ₁ y).const_mul (A s))
    · intro y
      exact (hr₂ s y q.2).sub ((hΦ₂ y).const_mul (A s))
    · fun_prop
    · intro y hy
      exact hmax s hsq.1 (y,q.2) ⟨hy,hsq.2.2⟩
  have hax : Gz (s,q) = 0 ∧ Gzz (s,q) ≤ 0 := by
    apply jet (g := fun y => D (s,(q.1,y)))
      (g₁ := fun y => Gz (s,(q.1,y))) (g₂ := fun y => Gzz (s,(q.1,y))) hq.2
    · intro y
      exact ((hz₁ s q.1 y).sub_const W).sub_const (A s * Φ q.1)
    · intro y
      exact hz₂ s q.1 y
    · fun_prop
    · intro y hy
      exact hmax s hsq.1 (q.1,y) ⟨hsq.2.1,hy⟩
  obtain ⟨hb, hpde⟩ := hbalance s ⟨hs₀,hsq.1.2⟩ q hq
  have hElow : E u ≤ E q.1 :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsq.2.1.2 hK.le))
  have hlin : (μ - β s)*Φ q.1 <
      b (s,q)*(K*E q.1) - ν*(-(K*K*E q.1)) := by
    have heq : ν*K*(K*E q.1) = (M+1)*(K*E q.1) := by rw [hνK]
    nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hK.le (hEpos _).le),
      mul_le_mul_of_nonneg_left (hrΦ q.1 (hl.trans hsq.2.1.1)) hD.2.1,
      mul_le_mul_of_nonneg_left hElow hK.le, heq, hμ4, hμ,
      mul_le_mul_of_nonneg_left hP.2 hμ.le]
  have hsec : Grr (s,q) + Gzz (s,q) ≤ A s*(-(K*K*E q.1)) := by
    linarith only [hrad.2,hax.2]
  rw [sub_eq_zero.mp hrad.1, hax.1, mul_zero, add_zero] at hpde
  nlinarith only [hpde, hdt, mul_le_mul_of_nonneg_left hsec hν.le,
    mul_lt_mul_of_pos_left hlin hD.1,
    mul_le_mul_of_nonneg_right hD.2.2.2 (zero_le_one.trans hP.1),
    mul_le_mul_of_nonneg_left hP.1 hD.2.2.1]
```
