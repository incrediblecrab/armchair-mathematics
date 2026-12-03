import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


-- from e01/library/l00
theorem reflect_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ k => exact hnt ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hc : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
    completedRiemannZeta_one_sub, hc, zero_div]

-- from e01/library/l01
theorem P_iff_right_half_strip :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hhalf htop hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re] at hhalf <;>
        linarith [show (0 : ℝ) ≤ n by positivity]
    have h1 : s ≠ 1 := by
      rintro rfl
      simpa using htop
    exact (ne_of_gt hhalf) (h s hz hnt h1)
  · intro h s hz hnt h1
    have upper : ∀ z : ℂ, riemannZeta z = 0 → z.re ≤ 1 / 2 := by
      intro z hzero
      apply le_of_not_gt
      intro hright
      have htop : z.re < 1 :=
        lt_of_not_ge (fun hge => riemannZeta_ne_zero_of_one_le_re hge hzero)
      exact h z hright htop hzero
    have href := upper (1 - s) (reflect_nontrivial_zero hz hnt h1)
    rw [Complex.sub_re, Complex.one_re] at href
    linarith [upper s hz]

open Set Filter Metric
open scoped Topology

namespace RectSearch

def box (a b c d : ℚ) : Set ℂ :=
  (Complex.re ⁻¹' Ioo (a : ℝ) (b : ℝ)) ∩
  (Complex.im ⁻¹' Ioo (c : ℝ) (d : ℝ))

private theorem closed_bounds {a b c d : ℚ} {w : ℂ}
    (hw : w ∈ closure (box a b c d)) :
    w.re ∈ Icc (a : ℝ) (b : ℝ) ∧ w.im ∈ Icc (c : ℝ) (d : ℝ) := by
  let V : Set ℂ := (Complex.re ⁻¹' Icc (a : ℝ) (b : ℝ)) ∩
    (Complex.im ⁻¹' Icc (c : ℝ) (d : ℝ))
  have hV : IsClosed V :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hsub : box a b c d ⊆ V := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  exact closure_minimal hsub hV hw

private theorem box_bounded (a b c d : ℚ) : Bornology.IsBounded (box a b c d) := by
  let p : ℂ := ⟨(a : ℝ), (c : ℝ)⟩
  apply (isCompact_closedBall p (((b : ℝ) - a) + ((d : ℝ) - c))).isBounded.subset
  intro w hw
  change dist w p ≤ _
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |w.re - (a : ℝ)| + |w.im - (c : ℝ)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hw.1.1.le), abs_of_nonneg (sub_nonneg.mpr hw.2.1.le)]
  exact add_le_add (sub_le_sub_right hw.1.2.le _) (sub_le_sub_right hw.2.2.le _)

private theorem isolating_radius {s : ℂ} (hs : s.re < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, dist z s < r → z ≠ s → riemannZeta z ≠ 0 := by
  let U : Set ℂ := {z | z.re < 1}
  have hopen : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ U := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have hd : DifferentiableOn ℂ riemannZeta U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa [U] using hz
  have ha := hd.analyticOnNhd hopen
  rcases (ha s hs).eventually_eq_zero_or_eventually_ne_zero with he | hn
  · have hall : EqOn riemannZeta (fun _ : ℂ => (0 : ℂ)) U :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        hconv.isPreconnected (show s ∈ U from hs) he
    have hzero := hall (show (0 : ℂ) ∈ U by norm_num [U])
    norm_num [riemannZeta_zero] at hzero
  · exact Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn)

private theorem enclose {s : ℂ} {r : ℝ}
    (hl : 1 / 2 < s.re) (hu : s.re < 1) (hr : 0 < r) :
    ∃ a b c d : ℚ,
      1 / 2 < (a : ℝ) ∧ (a : ℝ) < s.re ∧ s.re < (b : ℝ) ∧ (b : ℝ) < 1 ∧
      (c : ℝ) < s.im ∧ s.im < (d : ℝ) ∧
      ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ (b : ℝ) →
        (c : ℝ) ≤ z.im → z.im ≤ (d : ℝ) → dist z s < r := by
  obtain ⟨a, ha, has⟩ := exists_rat_btwn
    (max_lt hl (show s.re - r / 2 < s.re by linarith))
  obtain ⟨b, hsb, hb⟩ := exists_rat_btwn
    (lt_min hu (show s.re < s.re + r / 2 by linarith))
  obtain ⟨c, hc, hcs⟩ := exists_rat_btwn (show s.im - r / 2 < s.im by linarith)
  obtain ⟨d, hsd, hd⟩ := exists_rat_btwn (show s.im < s.im + r / 2 by linarith)
  have ha' := lt_of_le_of_lt (le_max_right _ _) ha
  have hb' := lt_of_lt_of_le hb (min_le_right _ _)
  refine ⟨a, b, c, d, lt_of_le_of_lt (le_max_left _ _) ha, has, hsb,
    lt_of_lt_of_le hb (min_le_left _ _), hcs, hsd, ?_⟩
  intro z haz hzb hcz hzd
  have hx : |z.re - s.re| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy : |z.im - s.im| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm]
  calc
    ‖z - s‖ ≤ |(z - s).re| + |(z - s).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < r := by simpa only [Complex.sub_re, Complex.sub_im, add_halves] using add_lt_add hx hy

theorem notP_iff_rational_rectangle_gap :
    ¬ P ↔ ∃ a b c d u v e : ℚ,
      1 / 2 < (a : ℝ) ∧ (b : ℝ) < 1 ∧ 0 < (e : ℝ) ∧
      (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) ∈ box a b c d ∧
      ‖riemannZeta ⟨(u : ℝ), (v : ℝ)⟩‖ < (e : ℝ) ∧
      ∀ w ∈ frontier (box a b c d), (e : ℝ) < ‖riemannZeta w‖ := by
  classical
  constructor
  · intro h
    rw [P_iff_right_half_strip] at h
    push Not at h
    obtain ⟨s, hl, hu, hz⟩ := h
    obtain ⟨r, hr, hNZ⟩ := isolating_radius hu
    obtain ⟨a, b, c, d, ha, has, hsb, hb, hcs, hsd, hball⟩ := enclose hl hu hr
    let U := box a b c d
    have ho : IsOpen U :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)
    have hsU : s ∈ U := ⟨⟨has, hsb⟩, ⟨hcs, hsd⟩⟩
    have hsi : s ∈ interior U := by rwa [ho.interior_eq]
    have hdist {w : ℂ} (hw : w ∈ closure U) : dist w s < r := by
      obtain ⟨hx, hy⟩ := closed_bounds (a := a) (b := b) (c := c) (d := d) hw
      exact hball _ hx.1 hx.2 hy.1 hy.2
    have hcomp : IsCompact (frontier U) :=
      (isCompact_closedBall s r).of_isClosed_subset isClosed_frontier
        (fun w hw => mem_closedBall.mpr (hdist (frontier_subset_closure hw)).le)
    have hcont {w : ℂ} (hw : w ∈ closure U) : ContinuousAt riemannZeta w := by
      have hlt := (closed_bounds (a := a) (b := b) (c := c) (d := d) hw).1.2.trans_lt hb
      apply DifferentiableAt.continuousAt (𝕜 := ℂ)
      apply differentiableAt_riemannZeta
      rintro rfl
      simpa using hlt
    have hnorm : ContinuousOn (fun w : ℂ => ‖riemannZeta w‖) (frontier U) :=
      fun w hw => (hcont (frontier_subset_closure hw)).norm.continuousWithinAt
    have hgap : ∃ e : ℚ, 0 < (e : ℝ) ∧ ∀ w ∈ frontier U, (e : ℝ) < ‖riemannZeta w‖ := by
      by_cases hne : (frontier U).Nonempty
      · obtain ⟨w, hw, hmin⟩ := hcomp.exists_isMinOn hne hnorm
        have hn : riemannZeta w ≠ 0 :=
          hNZ w (hdist (frontier_subset_closure hw)) (fun heq => hw.2 (heq.symm ▸ hsi))
        obtain ⟨e, he, hew⟩ := exists_rat_btwn (norm_pos_iff.mpr hn)
        refine ⟨e, he, fun z hz' => hew.trans_le ?_⟩
        first
        | exact hmin z hz'
        | exact hmin hz'
        | exact (isMinOn_iff.mp hmin) z hz'
        | exact (isMinOn_iff.mp hmin) hz'
      · exact ⟨1, by norm_num, fun w hw => (hne ⟨w, hw⟩).elim⟩
    obtain ⟨e, he, hbd⟩ := hgap
    have hlt : ‖riemannZeta s‖ < (e : ℝ) := by simpa [hz] using he
    have ht : Tendsto (fun w : ℂ => ‖riemannZeta w‖) (𝓝 s) (𝓝 ‖riemannZeta s‖) :=
      (hcont (subset_closure hsU)).norm
    have hsmall : ∀ᶠ w in 𝓝 s, ‖riemannZeta w‖ < (e : ℝ) := (tendsto_order.1 ht).2 _ hlt
    have hmem : ∀ᶠ w in 𝓝 s, w ∈ U := ho.mem_nhds hsU
    obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp (hmem.and hsmall)
    obtain ⟨u, u', v, v', _, hus, hsu, _, hvs, hsv, hfit⟩ := enclose hl hu hε
    let w : ℂ := ⟨(u : ℝ), (v : ℝ)⟩
    have hw : dist w s < ε := hfit w le_rfl (hus.trans hsu).le le_rfl (hvs.trans hsv).le
    have hsample : w ∈ U ∧ ‖riemannZeta w‖ < (e : ℝ) := hnear w hw
    exact ⟨a, b, c, d, u, v, e, ha, hb, he, hsample.1, hsample.2, hbd⟩
  · rintro ⟨a, b, c, d, u, v, e, ha, hb, he, hm, hc, hbd⟩ hP
    let U := box a b c d
    let s : ℂ := ⟨(u : ℝ), (v : ℝ)⟩
    change s ∈ U at hm
    change ‖riemannZeta s‖ < (e : ℝ) at hc
    have hstrip {w : ℂ} (hw : w ∈ closure U) : 1 / 2 < w.re ∧ w.re < 1 := by
      have hx := (closed_bounds (a := a) (b := b) (c := c) (d := d) hw).1
      exact ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have hn : ∀ w ∈ closure U, riemannZeta w ≠ 0 :=
      fun w hw => P_iff_right_half_strip.mp hP w (hstrip hw).1 (hstrip hw).2
    have hf : DifferentiableOn ℂ riemannZeta (closure U) := by
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_riemannZeta
      rintro rfl
      simpa using (hstrip hw).2
    have hi := hf.inv hn
    have hd : DiffContOnCl ℂ (riemannZeta⁻¹) U :=
      ⟨hi.mono subset_closure, hi.continuousOn⟩
    have hinv : ∀ w ∈ frontier U, ‖(riemannZeta⁻¹) w‖ ≤ (e : ℝ)⁻¹ := by
      intro w hw
      change ‖(riemannZeta w)⁻¹‖ ≤ (e : ℝ)⁻¹
      rw [norm_inv]
      exact (inv_le_inv₀ (he.trans (hbd w hw)) he).2 (hbd w hw).le
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (box_bounded a b c d)
      hd hinv (subset_closure hm)
    change ‖(riemannZeta s)⁻¹‖ ≤ (e : ℝ)⁻¹ at hle
    rw [norm_inv] at hle
    exact (not_le_of_gt hc)
      ((inv_le_inv₀ (norm_pos_iff.mpr (hn s (subset_closure hm))) he).1 hle)

end RectSearch



end Problem
