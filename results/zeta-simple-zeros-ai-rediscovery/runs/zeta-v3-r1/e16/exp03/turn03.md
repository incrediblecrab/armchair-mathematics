```lean
namespace WeightedOccupation

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

def J (F : ℝ → ℝ) (q : ℕ) (a b h : ℝ) : ℝ :=
  (∫ x in Icc a b ∩ {t | |F t| ≤ h}, |deriv F x| ^ q) / (2 * h)

theorem integral_abs_pow_symm (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x in (-v)..v, |x| ^ k) = 2 * v ^ (k + 1) / ((k : ℝ) + 1) := by
  have hc : Continuous (fun x : ℝ => ((k : ℝ) + 1) * |x| ^ k) := by fun_prop
  have hn (x : ℝ) (hx : x ∈ uIcc (-v) 0) :
      HasDerivAt (fun y : ℝ => -((-y) ^ (k + 1))) (((k : ℝ) + 1) * |x| ^ k) x := by
    rw [uIcc_of_le (by linarith : -v ≤ 0)] at hx
    have ht : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    simpa [Function.comp_def, Pi.neg_def, abs_of_nonpos hx.2] using
      (((hasDerivAt_pow (k + 1) (-x)).comp x ht).neg)
  have hp (x : ℝ) (hx : x ∈ uIcc 0 v) :
      HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k : ℝ) + 1) * |x| ^ k) x := by
    rw [uIcc_of_le hv] at hx
    simpa [abs_of_nonneg hx.1] using (hasDerivAt_pow (k + 1) x)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hn (hc.intervalIntegrable (-v) 0)
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hc.intervalIntegrable 0 v)
  apply (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr
  calc
    _ = ∫ x in (-v)..v, ((k : ℝ) + 1) * |x| ^ k := by
      rw [intervalIntegral.integral_const_mul, mul_comm]
    _ = (∫ x in (-v)..0, ((k : ℝ) + 1) * |x| ^ k) +
        ∫ x in 0..v, ((k : ℝ) + 1) * |x| ^ k :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-v) 0) (hc.intervalIntegrable 0 v)).symm
    _ = _ := by rw [hi, hj]; simp; ring

theorem monomial (m q : ℕ) {v : ℝ} (hv : 0 < v) (hv₁ : v < 1) :
    J (fun x => x ^ (m + 1)) (q + 1) (-1) 1 (v ^ (m + 1)) =
      ((m : ℝ) + 1) ^ (q + 1) * v ^ (q * m) / ((((q + 1) * m : ℕ) : ℝ) + 1) := by
  have hset : Icc (-1 : ℝ) 1 ∩ {x : ℝ | |x ^ (m + 1)| ≤ v ^ (m + 1)} = Icc (-v) v := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      change |x ^ (m + 1)| ≤ v ^ (m + 1) at hx
      rw [abs_pow] at hx
      apply abs_le.mp
      by_contra! h
      have hh : v ^ (m + 1) < |x| ^ (m + 1) := by gcongr
      exact (not_lt_of_ge hx) hh
    · intro hx
      have ha : |x| ≤ v := abs_le.mpr hx
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change |x ^ (m + 1)| ≤ v ^ (m + 1)
      rw [abs_pow]
      gcongr
  have hd (x : ℝ) :
      |deriv (fun t : ℝ => t ^ (m + 1)) x| ^ (q + 1) =
        ((m : ℝ) + 1) ^ (q + 1) * |x| ^ ((q + 1) * m) := by
    rw [(hasDerivAt_pow (m + 1) x).deriv]
    simp [abs_mul, abs_pow, mul_pow, ← pow_mul, Nat.mul_comm,
      abs_of_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)]
  have he : v ^ ((q + 1) * m + 1) = v ^ (m + 1) * v ^ (q * m) := by
    rw [← pow_add]
    congr 1
    ring
  rw [J, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -v ≤ v)]
  simp_rw [hd]
  rw [intervalIntegral.integral_const_mul, integral_abs_pow_symm _ hv.le, he]
  have hden : (((q + 1) * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hv.ne', hden]

def SignedOn (F : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ deriv F x) ∨ (∀ x ∈ s, deriv F x ≤ 0)

theorem SignedOn.mono {F : ℝ → ℝ} {s t : Set ℝ} (ht : SignedOn F t) (hs : s ⊆ t) :
    SignedOn F s :=
  ht.imp (fun H x hx => H x (hs hx)) (fun H x hx => H x (hs hx))

theorem branch_mass {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ uIcc a b, DifferentiableAt ℝ F x)
    (hc : ContinuousOn (deriv F) (uIcc a b)) (hs : SignedOn F (uIcc a b)) :
    (∫ x in a..b, |deriv F x|) = |F b - F a| := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (hd x hx).hasDerivAt) hc.intervalIntegrable
  have hn : 0 ≤ ∫ x in a..b, |deriv F x| :=
    intervalIntegral.integral_nonneg hab (fun x _ => abs_nonneg _)
  rcases hs with hs | hs
  · have he : (∫ x in a..b, |deriv F x|) = ∫ x in a..b, deriv F x :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonneg (hs x hx)
    rw [he, hf] at hn ⊢
    exact (abs_of_nonneg hn).symm
  · have he : (∫ x in a..b, |deriv F x|) = ∫ x in a..b, -(deriv F x) :=
      intervalIntegral.integral_congr fun x hx => abs_of_nonpos (hs x hx)
    rw [he, intervalIntegral.integral_neg, hf] at hn ⊢
    exact (abs_of_nonpos (by linarith : F b - F a ≤ 0)).symm

theorem branch_error (q : ℕ) {F : ℝ → ℝ} {a b w δ : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ uIcc a b, DifferentiableAt ℝ F x)
    (hc : ContinuousOn (deriv F) (uIcc a b)) (hs : SignedOn F (uIcc a b))
    (hw : ∀ x ∈ Icc a b, abs (|deriv F x| ^ q - w) ≤ δ) :
    abs ((∫ x in a..b, |deriv F x| ^ (q + 1)) - w * |F b - F a|) ≤ δ * |F b - F a| := by
  have hm := branch_mass hab hd hc hs
  have ha : ContinuousOn (fun x => |deriv F x|) (uIcc a b) := hc.abs
  have hl : (∫ x in a..b, (w - δ) * |deriv F x|) ≤
      ∫ x in a..b, |deriv F x| ^ (q + 1) := by
    apply intervalIntegral.integral_mono_on hab (continuousOn_const.mul ha).intervalIntegrable
      (ha.pow _).intervalIntegrable
    intro x hx
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hw x hx)).1]) (abs_nonneg _)
  have hu : (∫ x in a..b, |deriv F x| ^ (q + 1)) ≤
      ∫ x in a..b, (w + δ) * |deriv F x| := by
    apply intervalIntegral.integral_mono_on hab (ha.pow _).intervalIntegrable
      (continuousOn_const.mul ha).intervalIntegrable
    intro x hx
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hw x hx)).2]) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul, hm] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem root_limit (q : ℕ) {F : ℝ → ℝ} {a r b : ℝ}
    (har : a < r) (hrb : r < b) (hf : F r = 0)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hc : ContinuousOn (deriv F) (Icc a b))
    (hl : StrictAntiOn (fun x => |F x|) (Icc a r))
    (hr : StrictMonoOn (fun x => |F x|) (Icc r b))
    (hsl : SignedOn F (Icc a r)) (hsr : SignedOn F (Icc r b)) :
    Tendsto (J F (q + 1) a b) (𝓝[>] 0) (𝓝 (|deriv F r| ^ q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hrab : r ∈ Icc a b := ⟨har.le, hrb.le⟩
  obtain ⟨d, hd₀, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp ((hc.abs.pow q) r hrab) (ε/2) (half_pos hε)
  let l := min (min (r-a) (b-r)) (d/2)
  have hl₀ : 0 < l := lt_min (lt_min (sub_pos.mpr har) (sub_pos.mpr hrb)) (half_pos hd₀)
  have hl₁ : l ≤ r-a := (min_le_left _ _).trans (min_le_left _ _)
  have hl₂ : l ≤ b-r := (min_le_left _ _).trans (min_le_right _ _)
  have hl₃ : l ≤ d/2 := min_le_right _ _
  have hlu : a ≤ r-l := by linarith
  have hlv : r+l ≤ b := by linarith
  have hfc : ContinuousOn F (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hL₀ : 0 < |F (r-l)| := by
    simpa [hf] using hl (show r-l ∈ Icc a r from ⟨hlu, by linarith⟩)
      (show r ∈ Icc a r from ⟨har.le, le_rfl⟩) (by linarith : r-l < r)
  have hR₀ : 0 < |F (r+l)| := by
    simpa [hf] using hr (show r ∈ Icc r b from ⟨le_rfl, hrb.le⟩)
      (show r+l ∈ Icc r b from ⟨by linarith, hlv⟩) (by linarith : r < r+l)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min |F (r-l)| |F (r+l)| :=
    (gt_mem_nhds (lt_min hL₀ hR₀)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with h hh hsmall
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' (show r-l ≤ r by linarith)
    (hfc.abs.mono (Icc_subset_Icc hlu hrb.le))
    (show h ∈ Icc |F r| |F (r-l)| from
      ⟨by simpa [hf] using hh.le, hsmall.le.trans (min_le_left _ _)⟩)
  obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (show r ≤ r+l by linarith)
    (hfc.abs.mono (Icc_subset_Icc har.le hlv))
    (show h ∈ Icc |F r| |F (r+l)| from
      ⟨by simpa [hf] using hh.le, hsmall.le.trans (min_le_right _ _)⟩)
  change |F u| = h at hue
  change |F v| = h at hve
  have huar : u ∈ Icc a r := ⟨hlu.trans hu.1, hu.2⟩
  have hvrb : v ∈ Icc r b := ⟨hv.1, hv.2.trans hlv⟩
  have hset : Icc a b ∩ {x : ℝ | |F x| ≤ h} = Icc u v := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      change |F x| ≤ h at hxF
      constructor
      · by_contra! hxu
        have ht : |F u| < |F x| := hl ⟨hx.1, hxu.le.trans hu.2⟩ huar hxu
        linarith
      · by_contra! hvx
        have ht : |F v| < |F x| := hr hvrb ⟨hv.1.trans hvx.le, hx.2⟩ hvx
        linarith
    · rintro ⟨hux, hxv⟩
      refine ⟨⟨huar.1.trans hux, hxv.trans hvrb.2⟩, ?_⟩
      change |F x| ≤ h
      rcases le_total x r with hxr | hrx
      · exact (hl.antitoneOn huar ⟨huar.1.trans hux, hxr⟩ hux).trans_eq hue
      · exact (hr.monotoneOn ⟨hrx, hxv.trans hvrb.2⟩ hvrb hxv).trans_eq hve
  have hw (x : ℝ) (hx : x ∈ Icc u v) :
      abs (|deriv F x| ^ q - |deriv F r| ^ q) ≤ ε/2 := by
    have hxab : x ∈ Icc a b := ⟨huar.1.trans hx.1, hx.2.trans hvrb.2⟩
    have hdist : dist x r < d := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hv.2, hx.1, hx.2]
    have H : dist (|deriv F x| ^ q) (|deriv F r| ^ q) < ε/2 := by
      first | exact hnear hxab hdist | exact hnear x hxab hdist
    simpa only [Real.dist_eq] using H.le
  have hL : uIcc u r ⊆ Icc a r := by
    rw [uIcc_of_le hu.2]
    exact Icc_subset_Icc huar.1 le_rfl
  have hR : uIcc r v ⊆ Icc r b := by
    rw [uIcc_of_le hv.1]
    exact Icc_subset_Icc le_rfl hvrb.2
  have hLab := hL.trans (Icc_subset_Icc (le_refl a) hrb.le)
  have hRab := hR.trans (Icc_subset_Icc har.le (le_refl b))
  have h₁ := branch_error q hu.2 (fun x hx => hd x (hLab hx)) (hc.mono hLab)
    (hsl.mono hL) (fun x hx => hw x ⟨hx.1, hx.2.trans hv.1⟩)
  have h₂ := branch_error q hv.1 (fun x hx => hd x (hRab hx)) (hc.mono hRab)
    (hsr.mono hR) (fun x hx => hw x ⟨hu.2.trans hx.1, hx.2⟩)
  rw [hf, zero_sub, abs_neg, hue] at h₁
  rw [hf, sub_zero, hve] at h₂
  rw [Real.dist_eq, J, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hu.2.trans hv.1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (((hc.mono hLab).abs.pow (q+1)).intervalIntegrable)
      (((hc.mono hRab).abs.pow (q+1)).intervalIntegrable)]
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

end
end WeightedOccupation
```
