```lean
structure GlueRay (a b : ℝ → ℝ) where
  top : ℝ → ℝ
  cont : Continuous top
  anti : Antitone top
  unbounded : ∀ M : ℝ, ∃ s, M ≤ top s
  root : ∀ s, b (top s) + s * a (top s) = 0
  above : ∀ s r, top s < r → 0 < b r + s * a r

theorem GlueRay.slope_pos {a b : ℝ → ℝ} (F : GlueRay a b) {s r : ℝ}
    (hr : F.top s < r) : 0 < a r := by
  obtain ⟨l, hl⟩ := F.unbounded r
  have hls : l ≤ s := by
    by_contra! h
    exact (not_lt_of_ge (F.anti h.le)) (hr.trans_le hl)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hls F.cont.continuousOn ⟨hr.le, hl⟩
  have hzero := F.root t
  rw [he] at hzero
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h
  nlinarith only [hh, hzero, F.above s r hr]

theorem GlueRay.align {a b c d : ℝ → ℝ} (F : GlueRay a b) (G : GlueRay c d) (z : ℝ) :
    ∃ s : ℝ, F.top s = G.top (z - s) := by
  obtain ⟨l, hl⟩ := F.unbounded (G.top z)
  obtain ⟨u, hu⟩ := G.unbounded (F.top 0)
  let L := min l 0
  let U := max (z - u) 0
  have hL : L ≤ 0 := min_le_right _ _
  have hU : 0 ≤ U := le_max_right _ _
  have h1 : G.top (z - L) ≤ F.top L :=
    (G.anti (by linarith)).trans (hl.trans (F.anti (min_le_left _ _)))
  have hz : z - U ≤ u := by
    have := le_max_left (z - u) 0
    dsimp [U]
    linarith
  have h2 : F.top U ≤ G.top (z - U) := (F.anti hU).trans (hu.trans (G.anti hz))
  have hcont : Continuous (fun s => F.top s - G.top (z - s)) :=
    F.cont.sub (G.cont.comp (continuous_const.sub continuous_id))
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (hL.trans hU) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F.top U - G.top (z - U)) (F.top L - G.top (z - L)) from
      ⟨sub_nonpos.mpr h2, sub_nonneg.mpr h1⟩)
  exact ⟨s, sub_eq_zero.mp hs⟩

theorem glue_ray_largest_root {a b c d : ℝ → ℝ} (F : GlueRay a b) (G : GlueRay c d)
    (z : ℝ) :
    ∃ s t r : ℝ, s + t = z ∧ F.top s = r ∧ G.top t = r ∧
      z * a r * c r + b r * c r + a r * d r = 0 ∧
      (∀ u > r, 0 < z * a u * c u + b u * c u + a u * d u) ∧
      (∀ s' t' : ℝ, s' + t' = z → r ≤ max (F.top s') (G.top t')) := by
  obtain ⟨s, hs⟩ := F.align G z
  let t := z - s
  let r := F.top s
  have ht : G.top t = r := hs.symm
  have he : s + t = z := by dsimp [t]; ring
  refine ⟨s,t,r,he,rfl,ht,?_,?_,?_⟩
  · have h1 : b r + s * a r = 0 := F.root s
    have h2 := G.root t
    rw [ht] at h2
    rw [← he]
    linear_combination c r * h1 + a r * h2
  · intro u hu
    have htu : G.top t < u := ht ▸ hu
    have hp := mul_pos (F.above s u hu) (G.slope_pos htu)
    have hq := mul_pos (F.slope_pos hu) (G.above t u htu)
    rw [← he]
    nlinarith only [hp, hq]
  · intro s' t' hz
    rcases le_total s' s with h | h
    · exact (F.anti h).trans (le_max_left _ _)
    · rw [← ht]
      exact (G.anti (show t' ≤ t by linarith)).trans (le_max_right _ _)

theorem glue_ray_no_positive_root_iff {a b c d : ℝ → ℝ} (F : GlueRay a b)
    (G : GlueRay c d) (z : ℝ) :
    (∀ u : ℝ, 0 < u → z * a u * c u + b u * c u + a u * d u ≠ 0) ↔
      ∃ s t : ℝ, s + t = z ∧ F.top s ≤ 0 ∧ G.top t ≤ 0 := by
  obtain ⟨s,t,r,he,hf,hg,hzero,hpos,hmin⟩ := glue_ray_largest_root F G z
  constructor
  · intro h
    have hr : r ≤ 0 := le_of_not_gt (fun hp => h r hp hzero)
    exact ⟨s,t,he,hf.trans_le hr,hg.trans_le hr⟩
  · rintro ⟨u,v,huv,hu,hv⟩ w hw
    exact (hpos w (((hmin u v huv).trans (max_le hu hv)).trans_lt hw)).ne'
```
