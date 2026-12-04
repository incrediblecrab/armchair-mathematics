```lean
namespace LevelBand

open Set Filter Topology

private theorem peak_above {f : ℝ → ℝ} {a m b y : ℝ}
    (hm : m ∈ Ioo a b) (hc : ContinuousOn f (Icc a b))
    (ha : y < |f a|) (hb : y < |f b|) (hdip : -y < f m)
    (hreg : ∀ x ∈ Ioo a b, |f x| ≤ y → deriv f x ≠ 0) :
    ∃ x ∈ Icc a b, y < f x := by
  by_contra! h
  have hab := (hm.1.trans hm.2).le
  have hm' : m ∈ Icc a b := ⟨hm.1.le, hm.2.le⟩
  have hleft : f a < -y := by
    by_contra! hn
    exact (not_lt_of_ge (abs_le.mpr ⟨hn, h a ⟨le_rfl, hab⟩⟩)) ha
  have hright : f b < -y := by
    by_contra! hn
    exact (not_lt_of_ge (abs_le.mpr ⟨hn, h b ⟨hab, le_rfl⟩⟩)) hb
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, hm'⟩ hc
  have H (z : ℝ) (hz : z ∈ Icc a b) : f z ≤ f x := by
    first | exact hmax hz | exact hmax z hz | exact (isMaxOn_iff.mp hmax) z hz
  have hlower := hdip.trans_le (H m hm')
  have hx' : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx.1 (fun e => (hleft.trans hlower).ne (congrArg f e)),
     lt_of_le_of_ne hx.2 (fun e => (hright.trans hlower).ne (congrArg f e.symm))⟩
  have hloc : IsLocalMax f x := by
    change ∀ᶠ z in 𝓝 x, f z ≤ f x
    filter_upwards [Icc_mem_nhds hx'.1 hx'.2] with z hz
    exact H z hz
  exact hreg x hx' (abs_le.mpr ⟨hlower.le, h x hx⟩) hloc.deriv_eq_zero

theorem regular_level_in_dip {f : ℝ → ℝ} {a m b y u : ℝ}
    (hm : m ∈ Ioo a b) (hc : ContinuousOn f (Icc a b))
    (ha : y < |f a|) (hb : y < |f b|) (hdip : |f m| < y)
    (hreg : ∀ x ∈ Ioo a b, |f x| ≤ y → deriv f x ≠ 0)
    (hu : |u| ≤ y) :
    ∃ x ∈ Ioo a b, f x = u ∧ deriv f x ≠ 0 := by
  obtain ⟨q, hq, hhi⟩ := peak_above hm hc ha hb (abs_lt.mp hdip).1 hreg
  have negReg (x : ℝ) (hx : x ∈ Ioo a b) (hband : |-f x| ≤ y) :
      deriv (fun z => -f z) x ≠ 0 := by
    have hn := hreg x hx (by simpa using hband)
    first | simpa using hn | simpa [deriv_fun_neg] using hn | simpa [deriv.neg] using hn
  obtain ⟨p, hp, hn⟩ := peak_above (f := fun z => -f z) hm hc.neg
    (by simpa using ha) (by simpa using hb)
    (by simpa using neg_lt_neg (abs_lt.mp hdip).2) negReg
  have hlo : f p < -y := by dsimp at hn; linarith
  have hpu := hlo.trans_le (abs_le.mp hu).1
  have huq := ((abs_le.mp hu).2).trans_lt hhi
  have hhit : u ∈ f '' Icc a b := by
    rcases le_total p q with h | h
    · have hsub : Icc p q ⊆ Icc a b := fun _ hz => ⟨hp.1.trans hz.1, hz.2.trans hq.2⟩
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc h (hc.mono hsub) ⟨hpu.le, huq.le⟩
      exact ⟨t, hsub ht, he⟩
    · have hsub : Icc q p ⊆ Icc a b := fun _ hz => ⟨hq.1.trans hz.1, hz.2.trans hp.2⟩
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' h (hc.mono hsub) ⟨hpu.le, huq.le⟩
      exact ⟨t, hsub ht, he⟩
  obtain ⟨t, ht, he⟩ := hhit
  have htband : |f t| ≤ y := he ▸ hu
  have hti : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 (fun e => (not_lt_of_ge htband) (e ▸ ha)),
     lt_of_le_of_ne ht.2 (fun e => (not_lt_of_ge htband) (e.symm ▸ hb))⟩
  exact ⟨t, hti, he, hreg t hti htband⟩

theorem regular_of_complex_speed {f : ℝ → ℝ} {w : ℝ → ℂ} {t y L : ℝ}
    (hf : DifferentiableAt ℝ f t) (hw : DifferentiableAt ℝ w t)
    (hL : ‖deriv w t‖ ≤ L) (hband : |f t| ≤ y)
    (hspeed : L * y < ‖deriv (fun x : ℝ => w x * (f x : ℂ)) t‖) :
    deriv f t ≠ 0 := by
  intro hz
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) (f t) := by
    first | exact Complex.ofRealCLM.hasDerivAt | exact?
  have hzero : HasDerivAt (fun x : ℝ => (f x : ℂ)) (0 : ℂ) t := by
    first | simpa [hz, Function.comp_def] using hreal.scomp t hf.hasDerivAt
          | simpa [hz, Function.comp_def] using hreal.comp t hf.hasDerivAt
  have hd : deriv (fun x : ℝ => w x * (f x : ℂ)) t = deriv w t * (f t : ℂ) := by
    simpa [mul_comm] using (hw.hasDerivAt.mul hzero).deriv
  rw [hd, norm_mul] at hspeed
  have hnorm : ‖(f t : ℂ)‖ = |f t| := by simp
  rw [hnorm] at hspeed
  exact (not_lt_of_ge (mul_le_mul hL hband (abs_nonneg _) ((norm_nonneg _).trans hL))) hspeed

end LevelBand
```
