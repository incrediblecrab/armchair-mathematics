```lean
namespace LevelBand

open Set Filter Topology

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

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
  have H (z : ℝ) (hz : z ∈ Icc a b) : f z ≤ f x := hmax hz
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
  have hlo : f p < -y := by
    change y < -f p at hn
    linarith only [hn]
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
  have htband : |f t| ≤ y := by rwa [he]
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
    change deriv (w * fun x : ℝ => (f x : ℂ)) t = _
    first
    | simpa only [mul_zero, zero_mul, add_zero, zero_add] using (hw.hasDerivAt.mul hzero).deriv
    | simpa [mul_comm] using (hw.hasDerivAt.mul hzero).deriv
  rw [hd, norm_mul] at hspeed
  have hnorm : ‖(f t : ℂ)‖ = |f t| := by simp [Real.norm_eq_abs]
  rw [hnorm] at hspeed
  exact (not_lt_of_ge (mul_le_mul hL hband (abs_nonneg _) ((norm_nonneg _).trans hL))) hspeed

private theorem simple_order {F : ℂ → ℂ} {s : ℂ}
    (ha : AnalyticAt ℂ F s) (hz : F s = 0) (hd : deriv F s ≠ 0) :
    analyticOrderAt F s = 1 := by
  have hnt : analyticOrderAt F s ≠ ⊤ := by
    intro ht
    have he : F =ᶠ[𝓝 s] fun _ => 0 := analyticOrderAt_eq_top.mp ht
    have hv : deriv F s = deriv (fun _ : ℂ => (0 : ℂ)) s := he.deriv.eq_of_nhds
    exact hd (by simpa using hv)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt F s :=
    WithTop.ne_top_iff_exists.mp hnt
  cases n with
  | zero =>
    have h0 : analyticOrderAt F s = 0 := by simpa using hn.symm
    exact False.elim ((analyticOrderAt_eq_zero.mp h0).elim (fun h => h ha) (fun h => h hz))
  | succ n =>
    cases n with
    | zero => simpa using hn.symm
    | succ j =>
      obtain ⟨g, hg, hu, he⟩ := ha.analyticOrderAt_eq_natCast.mp hn.symm
      simp only [smul_eq_mul] at he
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (r := s) (j+1) hg hu
      have hv := (he.deriv.trans hb).eq_of_nhds
      exact False.elim (hd (by simpa using hv))

theorem dip_family_le_count {T y : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (hy : 0 ≤ y) (f : ℝ → ℝ) (l m r : Fin k → ℝ)
    (hdj : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hrange : ∀ i, 0 ≤ l i ∧ r i ≤ T)
    (hm : ∀ i, m i ∈ Ioo (l i) (r i))
    (hc : ∀ i, ContinuousOn f (Icc (l i) (r i)))
    (hl : ∀ i, y < |f (l i)|) (hr : ∀ i, y < |f (r i)|)
    (hdip : ∀ i, |f (m i)| < y)
    (hder : ∀ i, ∀ x ∈ Ioo (l i) (r i), |f x| ≤ y →
      deriv f x ≠ 0 ∧ deriv riemannZeta (⟨1/2, x⟩ : ℂ) ≠ 0)
    (hzeta : ∀ x, f x = 0 → riemannZeta (⟨1/2, x⟩ : ℂ) = 0) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  have hex (i : Fin k) : ∃ x ∈ Ioo (l i) (r i), f x = 0 ∧ deriv f x ≠ 0 :=
    regular_level_in_dip (hm i) (hc i) (hl i) (hr i) (hdip i)
      (fun x hx hh => (hder i x hx hh).1) (by simpa only [abs_zero] using hy)
  choose t ht hz _ using hex
  let z (i : Fin k) : ℂ := ⟨1/2, t i⟩
  let D (i : Fin k) : Set ℂ := Complex.im ⁻¹' Ioo (l i) (r i)
  apply certified_family_le_simpleCriticalZeroCount hN D (fun i => {z i})
  · intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj => Set.disjoint_left.mp (hdj hij) hi hj
  · intro i
    simp
  · intro i w hw
    obtain rfl : w = z i := by simpa using hw
    have he : 1 - (starRingEnd ℂ) (z i) = z i := by
      apply Complex.ext <;> norm_num [z, Complex.sub_re, Complex.sub_im]
    simp [he]
  · intro i w hw
    obtain rfl : w = z i := by simpa using hw
    have h0 : riemannZeta (z i) = 0 := hzeta _ (hz i)
    have hmem : z i ∈ nontrivialZerosUpTo T :=
      ⟨⟨h0, by norm_num [z], by norm_num [z]⟩,
        (hrange i).1.trans_lt (ht i).1, (ht i).2.le.trans (hrange i).2⟩
    have hne : z i ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      norm_num [z] at hh
    have ha : AnalyticAt ℂ riemannZeta (z i) := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      have hu : ({(1 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 (z i) :=
        isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne)
      filter_upwards [hu] with s hs
      have hs' : s ≠ 1 := by simpa using hs
      first | exact differentiableAt_riemannZeta hs' | exact differentiableAt_riemannZeta s hs' | exact?
    have hs := (hder i (t i) (ht i) (by simpa [hz i] using hy)).2
    exact ⟨ht i, hmem, by simpa using simple_order ha h0 hs⟩

end LevelBand
```
