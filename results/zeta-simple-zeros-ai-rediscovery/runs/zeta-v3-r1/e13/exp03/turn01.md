```lean
namespace ThirdOrderCells

open Set MeasureTheory

private theorem next_rolle {F G : ℝ → ℝ} {r x : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hr : r ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : r ≠ x) (he : F r = F x) :
    ∃ y ∈ Icc (0 : ℝ) 1, y ≠ r ∧ G y = 0 := by
  have step (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hab : a < b) (hv : F a = F b) :
      ∃ y ∈ Ioo a b, y ∈ Icc (0 : ℝ) 1 ∧ G y = 0 := by
    have sub : Icc a b ⊆ Icc (0 : ℝ) 1 :=
      fun _ ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope F G hab
      (fun t ht => (hd t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (sub ⟨ht.1.le, ht.2.le⟩))
    exact ⟨y, hy, sub ⟨hy.1.le, hy.2.le⟩, by simpa [hv] using hy'⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y, hy, hyI, hz⟩ := step r x hr hx h he
    exact ⟨y, hyI, hy.1.ne', hz⟩
  · obtain ⟨y, hy, hyI, hz⟩ := step x r hx hr h he.symm
    exact ⟨y, hyI, hy.2.ne, hz⟩

theorem normalized_taylor {f g h j : ℝ → ℝ} {r : ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (j t) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, |j t| ≤ 6)
    (hr : r ∈ Icc (0 : ℝ) 1) (hf₀ : f r = 0) (hg₀ : g r = 0) (hh₀ : h r = 0)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |f x| ≤ |x-r|^3 := by
  by_cases he : x = r
  · simp [he, hf₀]
  let k := f x / (x-r)^3
  have hk : k * (x-r)^3 = f x :=
    div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr he))
  let F := fun t : ℝ => f t - k*(t-r)^3
  let G := fun t : ℝ => g t - (3*k)*(t-r)^2
  let H := fun t : ℝ => h t - (6*k)*(t-r)
  have dt (t : ℝ) : HasDerivAt (fun u : ℝ => u-r) 1 t := by
    simpa using (hasDerivAt_id t).sub_const r
  have dF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    convert (df t ht).sub (((dt t).pow 3).const_mul k) using 1 <;> dsimp [F, G] <;> ring
  have dG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt G (H t) t := by
    convert (dg t ht).sub (((dt t).pow 2).const_mul (3*k)) using 1 <;> dsimp [G, H] <;> ring
  have dH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (j t - 6*k) t := by
    simpa [H] using (dh t ht).sub ((dt t).const_mul (6*k))
  obtain ⟨u, hu, hur, hGu⟩ := next_rolle dF hr hx he.symm (by simp [F, hf₀, hk])
  obtain ⟨v, hv, hvr, hHv⟩ := next_rolle dG hr hu hur.symm (by simp [G, hg₀, hGu])
  obtain ⟨w, hw, _, hwj⟩ := next_rolle (G := fun t => j t - 6*k) dH hr hv hvr.symm
    (by simp [H, hh₀, hHv])
  have hw' : j w = 6*k := sub_eq_zero.mp hwj
  have hb := hj w hw
  rw [hw', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at hb
  have hk₁ : |k| ≤ 1 := by linarith only [hb]
  calc
    |f x| = |k| * |x-r|^3 := by rw [← hk, abs_mul, abs_pow]
    _ ≤ 1 * |x-r|^3 := mul_le_mul_of_nonneg_right hk₁ (by positivity)
    _ = _ := one_mul _

theorem clipped_sublevel_length {f : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ |x-r|^3) :
    1/4 ≤ (volume {x ∈ Icc (0 : ℝ) 1 | |f x| ≤ 1/64}).toReal := by
  let E := {x ∈ Icc (0 : ℝ) 1 | |f x| ≤ 1/64}
  change 1/4 ≤ (volume E).toReal
  have sub : E ⊆ Icc (0 : ℝ) 1 := fun _ hx => hx.1
  have hfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono sub)
  have segment (a b : ℝ) (hlen : b-a = 1/4) (hs : Icc a b ⊆ E) :
      1/4 ≤ (volume E).toReal := by
    have hm := ENNReal.toReal_mono hfin (measure_mono hs)
    simpa only [Real.volume_Icc, hlen, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)]
      using hm
  have small (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hd : |x-r| ≤ 1/4) : x ∈ E := by
    refine ⟨hx, (hf x hx).trans ?_⟩
    calc
      |x-r|^3 ≤ (1/4 : ℝ)^3 := by gcongr
      _ = 1/64 := by norm_num
  by_cases h : r ≤ 3/4
  · apply segment r (r+1/4) (by ring)
    rintro x ⟨ha, hb⟩
    exact small x ⟨hr.1.trans ha, by linarith⟩ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · apply segment (r-1/4) r (by ring)
    rintro x ⟨ha, hb⟩
    exact small x ⟨by linarith, hb.trans hr.2⟩ (abs_le.mpr ⟨by linarith, by linarith⟩)

end ThirdOrderCells
```
