```lean
open Set Filter
open scoped Topology

-- G is the angular momentum in meridional coordinates (ρ,z). The coefficient
-- b includes the bounded radial drift and ν/ρ on the annulus. Neither the
-- dilation rate a nor the axial drift c needs a bound.
set_option maxHeartbeats 2000000 in
theorem two_tilt_angular_momentum_force_floor
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f)
    {G Gr Gz Grr Gzz : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hrr : Continuous Grr) (hzz : Continuous Gzz)
    (hr₁ : ∀ r z, HasDerivAt (fun s => G (s,z)) (Gr (r,z)) r)
    (hr₂ : ∀ r z, HasDerivAt (fun s => Gr (s,z)) (Grr (r,z)) r)
    (hz₁ : ∀ r z, HasDerivAt (fun s => G (r,s)) (Gz (r,z)) z)
    (hz₂ : ∀ r z, HasDerivAt (fun s => Gz (r,s)) (Gzz (r,z)) z)
    {l u d e ν M gap : ℝ} (hl : 0 ≤ l) (hν : 0 < ν)
    (hM : 0 ≤ M) (hgap : 0 < gap)
    {w : ℝ × ℝ} (hw : w ∈ Icc l u ×ˢ Icc d e)
    (hwall : ∀ q ∈ Icc l u ×ˢ Icc d e,
      q ∉ Ioo l u ×ˢ Ioo d e → G q + gap ≤ G w) :
    ∃ η > 0, ∃ C ≥ 0, ∀ a : ℝ, ∃ q ∈ Ioo l u ×ˢ Ioo d e,
      ∀ b c : ℝ, |b| ≤ M → ∀ r ≥ (0 : ℝ), ∀ x t, 0 ≤ t →
        η - C * r^3 ≤
          (b + a*q.1) * Gr q + c * Gz q - ν * (Grr q + Gzz q)
            - r^3 * q.1 * ‖f x t‖ := by
  have jet {g g₁ g₂ : ℝ → ℝ} {A B s : ℝ} (hs : s ∈ Ioo A B)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y)
      (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) (hc : Continuous g₂)
      (hm : ∀ y ∈ Icc A B, g y ≤ g s) :
      g₁ s = 0 ∧ g₂ s ≤ 0 := by
    have hloc : IsLocalMax g s := by
      change ∀ᶠ y in 𝓝 s, g y ≤ g s
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact hm y ⟨hy.1.le, hy.2.le⟩
    have hzero : g₁ s = 0 := by
      first
      | exact hloc.hasDerivAt_eq_zero (h₁ s)
      | exact (h₁ s).deriv.symm.trans hloc.deriv_eq_zero
      | exact (h₁ s).deriv.symm.trans (hloc.deriv_eq_zero (h₁ s).differentiableAt)
    refine ⟨hzero, le_of_not_gt fun hpos => ?_⟩
    have hn : {y : ℝ | 0 < g₂ y} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hc).mem_nhds hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := min B (s + ε/2)
    have hsv : s < v := lt_min hs.2 (by linarith)
    have hvB : v ≤ B := min_le_left _ _
    have hvε : v ≤ s + ε/2 := min_le_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hsv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyle : g₁ y ≤ 0 := hys.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm v ⟨hs.1.le.trans hsv.le, hvB⟩)) (sub_nonneg.mpr hsv.le))
    obtain ⟨z, hz, hzs⟩ := exists_deriv_eq_slope g₁ hy.1
      (fun z _ => (h₂ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₂ z).differentiableAt.differentiableWithinAt)
    rw [(h₂ z).deriv, hzero, sub_zero] at hzs
    have hzb : z ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, hy.2]
    exact (not_lt_of_ge (hzs.trans_le
      (div_nonpos_of_nonpos_of_nonneg hyle (sub_nonneg.mpr hy.1.le)))) (hball hzb)

  let K := (M+1)/ν
  have hK : 0 < K := div_pos (by linarith) hν
  have hνK : ν*K = M+1 := by
    dsimp [K]
    field_simp [hν.ne'] <;> ring
  have tilt (k : ℝ) (hk : |k| = K) :
      ∃ q ∈ Ioo l u ×ˢ Ioo d e, ∃ η > 0, ∀ a b c : ℝ,
        a*k ≤ 0 → |b| ≤ M →
        η ≤ (b + a*q.1)*Gr q + c*Gz q - ν*(Grr q + Gzz q) := by
    let H : ℝ → ℝ := fun s => (gap/2) * Real.exp (k*s - K*u)
    have hHpos (s : ℝ) : 0 < H s := by dsimp [H]; positivity
    have hH₁ (s : ℝ) : HasDerivAt H (k * H s) s := by
      have hlin : HasDerivAt (fun y : ℝ => k*y - K*u) k s := by
        simpa using (((hasDerivAt_id s).const_mul k).sub_const (K*u))
      have h := (((Real.hasDerivAt_exp (k*s - K*u)).comp s hlin).const_mul (gap/2))
      convert h using 1 <;> first | rfl | dsimp [H, Function.comp_def] <;> ring
    have hHC : Continuous H := continuous_iff_continuousAt.mpr
      fun s => (hH₁ s).continuousAt
    have hHle (s : ℝ) (hs : s ∈ Icc l u) : H s ≤ gap/2 := by
      have hks : k*s ≤ K*u :=
        (mul_le_mul_of_nonneg_right ((le_abs_self k).trans_eq hk) (hl.trans hs.1)).trans
          (mul_le_mul_of_nonneg_left hs.2 hK.le)
      simpa only [H, Real.exp_zero, mul_one] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_nonpos.mpr hks))
          (show 0 ≤ gap/2 by positivity)
    let F : ℝ × ℝ → ℝ := fun q => G q + H q.1
    have hFC : Continuous F := hG.add (hHC.comp continuous_fst)
    have hcomp : IsCompact (Icc l u ×ˢ Icc d e) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn ⟨w, hw⟩ hFC.continuousOn
    have hm (y : ℝ × ℝ) (hy : y ∈ Icc l u ×ˢ Icc d e) : F y ≤ F q := by
      first | exact hmax hy | exact hmax y hy
    have hqi : q ∈ Ioo l u ×ˢ Ioo d e := by
      by_contra hout
      have hcmp := hm w hw
      change G w + H w.1 ≤ G q + H q.1 at hcmp
      linarith only [hcmp, hwall q hq hout, hHle q.1 hq.1, hHpos w.1, hgap]
    have hgr : Gr q + k*H q.1 = 0 ∧ Grr q + k*(k*H q.1) ≤ 0 := by
      apply jet (g := fun s => F (s,q.2))
        (g₁ := fun s => Gr (s,q.2) + k*H s)
        (g₂ := fun s => Grr (s,q.2) + k*(k*H s)) hqi.1
      · intro s
        exact (hr₁ s q.2).add (hH₁ s)
      · intro s
        exact (hr₂ s q.2).add ((hH₁ s).const_mul k)
      · fun_prop
      · intro s hs
        exact hm (s,q.2) ⟨hs, hq.2⟩
    have hgz : Gz q = 0 ∧ Gzz q ≤ 0 := by
      apply jet (g := fun s => F (q.1,s))
        (g₁ := fun s => Gz (q.1,s)) (g₂ := fun s => Gzz (q.1,s)) hqi.2
      · intro s
        exact (hz₁ q.1 s).add_const (H q.1)
      · intro s
        exact hz₂ q.1 s
      · fun_prop
      · intro s hs
        exact hm (q.1,s) ⟨hq.1, hs⟩
    refine ⟨q, hqi, K * H q.1, mul_pos hK (hHpos _), ?_⟩
    intro a b c hak hb
    have hkb : k*b ≤ K*M := calc
      k*b ≤ |k*b| := le_abs_self _
      _ = K*|b| := by rw [abs_mul, hk]
      _ ≤ K*M := mul_le_mul_of_nonneg_left hb hK.le
    have hsq : k*k = K*K := calc
      k*k = |k*k| := (abs_of_nonneg (mul_self_nonneg k)).symm
      _ = K*K := by rw [abs_mul, hk]
    have hcoef : K ≤ ν*(k*k) - (b + a*q.1)*k := by
      rw [hsq]
      nlinarith only [hkb, mul_nonpos_of_nonpos_of_nonneg hak (hl.trans hq.1.1),
        congrArg (fun y : ℝ => y*K) hνK]
    have hsec : Grr q + Gzz q ≤ -(k*(k*H q.1)) := by
      linarith only [hgr.2, hgz.2]
    have hfirst : Gr q = -(k*H q.1) := by linarith only [hgr.1]
    rw [hfirst, hgz.1, mul_zero, add_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (hHpos q.1).le,
      mul_le_mul_of_nonneg_left hsec hν.le]

  obtain ⟨qp, hqp, ep, hep, hp⟩ := tilt K (abs_of_pos hK)
  obtain ⟨qm, hqm, em, hem, hm⟩ := tilt (-K) (by rw [abs_neg, abs_of_pos hK])
  obtain ⟨C₀, hC₀⟩ := hf.decay 0 0
  refine ⟨min ep em, lt_min hep hem, max u 0 * max C₀ 0,
    mul_nonneg (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro a
  have pick : ∃ q ∈ Ioo l u ×ˢ Ioo d e, ∀ b c : ℝ, |b| ≤ M →
      min ep em ≤ (b + a*q.1)*Gr q + c*Gz q - ν*(Grr q + Gzz q) := by
    by_cases ha : a ≤ 0
    · exact ⟨qp, hqp, fun b c hb => (min_le_left _ _).trans
        (hp a b c (mul_nonpos_of_nonpos_of_nonneg ha hK.le) hb)⟩
    · exact ⟨qm, hqm, fun b c hb => (min_le_right _ _).trans
        (hm a b c (mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) (neg_nonpos.mpr hK.le)) hb)⟩
  obtain ⟨q, hq, hres⟩ := pick
  refine ⟨q, hq, ?_⟩
  intro b c hb r hr x t ht
  have hfx : ‖f x t‖ ≤ C₀ := by simpa using hC₀ x t ht
  have hforce : q.1 * ‖f x t‖ ≤ max u 0 * max C₀ 0 :=
    mul_le_mul (hq.1.2.le.trans (le_max_left _ _)) (hfx.trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  nlinarith only [hres b c hb, mul_le_mul_of_nonneg_left hforce (pow_nonneg hr 3)]
```
