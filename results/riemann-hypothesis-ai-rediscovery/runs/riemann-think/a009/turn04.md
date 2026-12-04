```lean
open Metric Set

theorem notP_iff_rational_disk_gap (ε : ℝ) (hε : 0 < ε) :
    ¬ P ↔ ∃ a b r h : ℚ,
      0 < (r : ℝ) ∧ (r : ℝ) < ε ∧ 0 < (h : ℝ) ∧
      1 / 2 < (a : ℝ) - (r : ℝ) ∧ (a : ℝ) + (r : ℝ) < 1 ∧
      ‖riemannZeta (⟨(a : ℝ), (b : ℝ)⟩ : ℂ)‖ < (h : ℝ) ∧
      ∀ w : ℂ, dist w (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) = (r : ℝ) →
        (h : ℝ) ≤ ‖riemannZeta w‖ := by
  have hre (u v : ℂ) : |u.re - v.re| ≤ dist u v := by
    simpa only [dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (u - v)
  constructor
  · intro hn
    obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
    obtain ⟨ρ, hρ, hiso⟩ := zeta_isolating_radius hu
    obtain ⟨r, hr, hlim⟩ := exists_rat_btwn
      (lt_min hε (lt_min (half_pos hρ)
        (lt_min (half_pos (sub_pos.mpr hl)) (half_pos (sub_pos.mpr hu)))))
    obtain ⟨hrε, hrest⟩ := lt_min_iff.mp hlim
    obtain ⟨hrρ, hsides⟩ := lt_min_iff.mp hrest
    obtain ⟨hleft, hright⟩ := lt_min_iff.mp hsides
    have hrad : 2 * (r : ℝ) < ρ := by linarith only [hrρ]

    let K := closedBall s (2 * (r : ℝ)) ∩ (ball s ((r : ℝ) / 2))ᶜ
    have hcompact : IsCompact K := by
      apply (isCompact_closedBall s (2 * (r : ℝ))).of_isClosed_subset
      · exact isClosed_closedBall.inter isOpen_ball.isClosed_compl
      · exact Set.inter_subset_left
    have hpole (w : ℂ) (hw : w ∈ K) : w ≠ 1 := by
      have hx := (abs_le.mp ((hre w s).trans (mem_closedBall.mp hw.1))).2
      rintro rfl
      simp only [Complex.one_re] at hx
      linarith only [hx, hright]
    have hnz (w : ℂ) (hw : w ∈ K) : riemannZeta w ≠ 0 := by
      apply hiso w ((mem_closedBall.mp hw.1).trans_lt hrad)
      rintro rfl
      exact hw.2 (mem_ball_self (half_pos hr))
    have hcont : ContinuousOn (fun w : ℂ => ‖riemannZeta w‖) K :=
      fun w hw => (differentiableAt_riemannZeta (hpole w hw)).continuousAt.norm.continuousWithinAt
    obtain ⟨g, hg, hmin⟩ : ∃ g : ℝ, 0 < g ∧ ∀ w ∈ K, g ≤ ‖riemannZeta w‖ := by
      by_cases hne : K.Nonempty
      · obtain ⟨x, hx, hm⟩ := hcompact.exists_isMinOn hne hcont
        refine ⟨‖riemannZeta x‖, norm_pos_iff.mpr (hnz x hx), ?_⟩
        intro w hw
        first
        | exact hm hw
        | exact hm w hw
        | exact (isMinOn_iff.mp hm) hw
        | exact (isMinOn_iff.mp hm) w hw
      · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩

    obtain ⟨h, hh, hhg⟩ := exists_rat_btwn hg
    have hs1 : s ≠ 1 := by rintro rfl; simpa using hu
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
      (differentiableAt_riemannZeta hs1).continuousAt (h : ℝ) hh
    let e := min δ ((r : ℝ) / 2)
    have he : 0 < e := lt_min hδ (half_pos hr)
    obtain ⟨a, hal, hau⟩ := exists_rat_btwn (show s.re - e / 2 < s.re by linarith only [he])
    obtain ⟨b, hbl, hbu⟩ := exists_rat_btwn (show s.im - e / 2 < s.im by linarith only [he])
    let p : ℂ := ⟨(a : ℝ), (b : ℝ)⟩
    have hps : dist p s < e := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      change |(a : ℝ) - s.re| + |(b : ℝ) - s.im| < e
      rw [abs_of_neg (sub_neg.mpr hau), abs_of_neg (sub_neg.mpr hbu)]
      linarith only [hal, hbl]
    have hpδ := hps.trans_le (show e ≤ δ from min_le_left _ _)
    have hpr := hps.trans_le (show e ≤ (r : ℝ) / 2 from min_le_right _ _)
    obtain ⟨hxl, hxu⟩ := abs_lt.mp ((hre p s).trans_lt hpr)
    change -((r : ℝ) / 2) < (a : ℝ) - s.re at hxl
    change (a : ℝ) - s.re < (r : ℝ) / 2 at hxu
    refine ⟨a, b, r, h, hr, hrε, hh, by linarith only [hleft, hxl, hr],
      by linarith only [hright, hxu, hr], ?_, ?_⟩
    · have hv : dist (riemannZeta p) (riemannZeta s) < (h : ℝ) := by
        first | exact hnear hpδ | exact hnear p hpδ
      simpa only [hz, dist_zero_right] using hv
    · intro w hw
      change dist w p = (r : ℝ) at hw
      refine hhg.le.trans (hmin w ⟨mem_closedBall.mpr ?_, ?_⟩)
      · linarith only [dist_triangle w p s, hw, hpr, hr]
      · intro hi
        have hws := mem_ball.mp hi
        have htr := dist_triangle w s p
        rw [dist_comm s p] at htr
        linarith only [hws, hpr, hw, htr]
  · rintro ⟨a, b, r, h, hr, _, _, hleft, hright, hc, hb⟩
    let p : ℂ := ⟨(a : ℝ), (b : ℝ)⟩
    have hcl : closure (ball p (r : ℝ)) ⊆ closedBall p (r : ℝ) :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    refine notP_of_boundary_gap (U := ball p (r : ℝ)) isBounded_ball ?_
      (z₀ := p) (mem_ball_self hr) (b := (h : ℝ)) hc ?_
    · intro w hw
      obtain ⟨hx, hy⟩ := abs_le.mp ((hre w p).trans (mem_closedBall.mp (hcl hw)))
      change -(r : ℝ) ≤ w.re - (a : ℝ) at hx
      change w.re - (a : ℝ) ≤ (r : ℝ) at hy
      exact ⟨by linarith only [hleft, hx], by linarith only [hright, hy]⟩
    · intro w hw
      apply hb w
      apply le_antisymm (mem_closedBall.mp (hcl hw.1))
      apply le_of_not_gt
      intro hi
      apply hw.2
      rw [isOpen_ball.interior_eq]
      exact mem_ball.mpr hi
```
