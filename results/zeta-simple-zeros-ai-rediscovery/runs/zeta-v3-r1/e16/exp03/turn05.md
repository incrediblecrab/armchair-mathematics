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
    change (w - δ) * |deriv F x| ≤ |deriv F x| ^ (q + 1)
    rw [pow_succ]
    have H : w - δ ≤ |deriv F x| ^ q := by linarith only [(abs_le.mp (hw x hx)).1]
    exact mul_le_mul_of_nonneg_right H (abs_nonneg _)
  have hu : (∫ x in a..b, |deriv F x| ^ (q + 1)) ≤
      ∫ x in a..b, (w + δ) * |deriv F x| := by
    apply intervalIntegral.integral_mono_on hab (ha.pow _).intervalIntegrable
      (continuousOn_const.mul ha).intervalIntegrable
    intro x hx
    change |deriv F x| ^ (q + 1) ≤ (w + δ) * |deriv F x|
    rw [pow_succ]
    have H : |deriv F x| ^ q ≤ w + δ := by linarith only [(abs_le.mp (hw x hx)).2]
    exact mul_le_mul_of_nonneg_right H (abs_nonneg _)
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
    have H : dist (|deriv F x| ^ q) (|deriv F r| ^ q) < ε/2 := hnear hxab hdist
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
  have hi₁ : IntervalIntegrable (fun x : ℝ => |deriv F x| ^ (q+1)) volume u r :=
    ((hc.mono hLab).abs.pow (q+1)).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun x : ℝ => |deriv F x| ^ (q+1)) volume r v :=
    ((hc.mono hRab).abs.pow (q+1)).intervalIntegrable
  rw [Real.dist_eq, J, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hu.2.trans hv.1),
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

private theorem oriented {F : ℝ → ℝ} {a b s : ℝ} (hs : s ≠ 0)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hc : ∀ x ∈ Icc a b, 0 ≤ s * deriv F x)
    (hi : ∀ x ∈ Ioo a b, 0 < s * deriv F x) :
    SignedOn F (Icc a b) ∧ (StrictMonoOn F (Icc a b) ∨ StrictAntiOn F (Icc a b)) := by
  have H {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      0 < s * (F y - F x) := by
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hxy
      (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
    have hsi := hi z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
    rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he, ← mul_assoc]
    exact mul_pos hsi (sub_pos.mpr hxy)
  rcases lt_or_gt_of_ne hs with hn | hp
  · refine ⟨Or.inr ?_, Or.inr ?_⟩
    · intro x hx
      by_contra! h
      exact (not_lt_of_ge (hc x hx)) (mul_neg_of_neg_of_pos hn h)
    · intro x hx y hy hxy
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr h))) (H hx hy hxy)
  · refine ⟨Or.inl ?_, Or.inl ?_⟩
    · intro x hx
      by_contra! h
      exact (not_lt_of_ge (hc x hx)) (mul_neg_of_pos_of_neg hp h)
    · intro x hx y hy hxy
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h))) (H hx hy hxy)

private theorem abs_ends {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : StrictMonoOn F (Icc a b) ∨ StrictAntiOn F (Icc a b)) :
    (F a = 0 → StrictMonoOn (fun x => |F x|) (Icc a b)) ∧
    (F b = 0 → StrictAntiOn (fun x => |F x|) (Icc a b)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases hm with hm | hm
  · constructor
    · intro hz x hx y hy hxy
      have H t (ht : t ∈ Icc a b) : 0 ≤ F t := by simpa [hz] using hm.monotoneOn ha ht ht.1
      change |F x| < |F y|
      simpa only [abs_of_nonneg (H x hx), abs_of_nonneg (H y hy)] using hm hx hy hxy
    · intro hz x hx y hy hxy
      have H t (ht : t ∈ Icc a b) : F t ≤ 0 := by simpa [hz] using hm.monotoneOn ht hb ht.2
      change |F y| < |F x|
      simpa only [abs_of_nonpos (H x hx), abs_of_nonpos (H y hy)] using neg_lt_neg (hm hx hy hxy)
  · constructor
    · intro hz x hx y hy hxy
      have H t (ht : t ∈ Icc a b) : F t ≤ 0 := by simpa [hz] using hm.antitoneOn ha ht ht.1
      change |F x| < |F y|
      simpa only [abs_of_nonpos (H x hx), abs_of_nonpos (H y hy)] using neg_lt_neg (hm hx hy hxy)
    · intro hz x hx y hy hxy
      have H t (ht : t ∈ Icc a b) : 0 ≤ F t := by simpa [hz] using hm.antitoneOn ht hb ht.2
      change |F y| < |F x|
      simpa only [abs_of_nonneg (H x hx), abs_of_nonneg (H y hy)] using hm hx hy hxy

theorem analytic_root_limit {F : ℝ → ℝ} {r : ℝ} (m : ℕ) (hF : AnalyticAt ℝ F r)
    (ho : analyticOrderAt F r = ((m+1 : ℕ) : ℕ∞)) :
    ∃ d > (0 : ℝ), ∀ e : ℝ, 0 < e → e ≤ d → ∀ q : ℕ,
      Tendsto (J F (q+1) (r-e) (r+e)) (𝓝[>] 0) (𝓝 (|deriv F r| ^ q)) := by
  obtain ⟨g, hg, hg₀, he⟩ := hF.analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at he
  have heq : F =ᶠ[𝓝 r] fun y : ℝ => (y-r)^(m+1)*g y := he
  have hv : F r = (r-r)^(m+1)*g r := heq.eq_of_nhds
  have hf : F r = 0 := by simpa using hv
  let G := fun x : ℝ => ((m : ℝ)+1)*g x + (x-r)*deriv g x
  have ht : AnalyticAt ℝ (fun x : ℝ => x-r) r := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℝ G r :=
    ((analyticAt_const (v := ((m : ℝ)+1))).mul hg).add (ht.mul hg.deriv)
  have hG₀ : G r ≠ 0 := by
    simpa [G] using mul_ne_zero (show (m : ℝ)+1 ≠ 0 by positivity) hg₀
  have hp : ∀ᶠ x in 𝓝 r, 0 < G r * G x := by
    have H : ContinuousAt (fun x => G r * G x) r := continuousAt_const.mul hG.continuousAt
    exact H.tendsto.eventually (lt_mem_nhds (mul_self_pos.mpr hG₀))
  have hD : ∀ᶠ x in 𝓝 r, deriv F x = (x-r)^m * G x := by
    filter_upwards [heq.deriv, hg.eventually_analyticAt] with x hx hxa
    have hlin : HasDerivAt (fun y : ℝ => y-r) 1 x := by
      simpa using (hasDerivAt_id x).sub_const r
    calc
      deriv F x = deriv (fun y : ℝ => (y-r)^(m+1)*g y) x := hx
      _ = _ := ((hlin.pow (m+1)).mul hxa.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [G, pow_succ]; ring
  obtain ⟨D, hD₀, hball⟩ := Metric.mem_nhds_iff.mp (hF.eventually_analyticAt.and (hD.and hp))
  refine ⟨D/2, half_pos hD₀, ?_⟩
  intro e he₀ heD q
  let a := r-e
  let b := r+e
  have har : a < r := by dsimp [a]; linarith
  have hrb : r < b := by dsimp [b]; linarith
  have H (x : ℝ) (hx : x ∈ Icc a b) :
      AnalyticAt ℝ F x ∧ deriv F x = (x-r)^m * G x ∧ 0 < G r * G x := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hx₁, hx₂⟩ := hx
    dsimp [a,b] at hx₁ hx₂
    constructor <;> linarith
  have hL : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hrb.le
  have hR : Icc r b ⊆ Icc a b := Icc_subset_Icc har.le le_rfl
  have EL (x : ℝ) (hx : x ∈ Icc a r) :
      ((-1 : ℝ)^m*G r)*deriv F x = (r-x)^m*(G r*G x) := by
    rw [(H x (hL hx)).2.1, show r-x = (-1)*(x-r) by ring, mul_pow]
    ring
  have ER (x : ℝ) (hx : x ∈ Icc r b) :
      G r*deriv F x = (x-r)^m*(G r*G x) := by
    rw [(H x (hR hx)).2.1]
    ring
  have SL := oriented (F := F)
    (mul_ne_zero (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hG₀)
    (fun x hx => (H x (hL hx)).1.differentiableAt)
    (fun x hx => by rw [EL x hx]; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (H x (hL hx)).2.2.le)
    (fun x hx => by
      have hxc : x ∈ Icc a r := ⟨hx.1.le, hx.2.le⟩
      rw [EL x hxc]
      exact mul_pos (pow_pos (sub_pos.mpr hx.2) _) (H x (hL hxc)).2.2)
  have SR := oriented (F := F) hG₀
    (fun x hx => (H x (hR hx)).1.differentiableAt)
    (fun x hx => by rw [ER x hx]; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) _) (H x (hR hx)).2.2.le)
    (fun x hx => by
      have hxc : x ∈ Icc r b := ⟨hx.1.le, hx.2.le⟩
      rw [ER x hxc]
      exact mul_pos (pow_pos (sub_pos.mpr hx.1) _) (H x (hR hxc)).2.2)
  exact root_limit q har hrb hf (fun x hx => (H x hx).1.differentiableAt)
    (fun x hx => (H x hx).1.deriv.continuousAt.continuousWithinAt)
    ((abs_ends har.le SL.2).2 hf) ((abs_ends hrb.le SR.2).1 hf) SL.1 SR.1

def simpleSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
    analyticOrderAt riemannZeta ρ = 1}

def moment (q : ℕ) (T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ simpleSet T, ‖deriv riemannZeta ρ‖ ^ q

private theorem finite_cs {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i)^2 ≤ (s.card : ℝ) * (∑ i ∈ s, (w i)^2) := by
  classical
  first
  | simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w
  | rcases s.eq_empty_or_nonempty with he | hn
    · simp [he]
    let n : ℝ := s.card
    let A : ℝ := ∑ i ∈ s, w i
    have hn₀ : 0 < n := by exact_mod_cast Finset.card_pos.mpr hn
    have H : 0 ≤ ∑ i ∈ s, (n^2*(w i)^2 - (2*n*A)*w i + A^2) := by
      apply Finset.sum_nonneg
      intro i _
      nlinarith only [sq_nonneg (n*w i - A)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at H
    change 0 ≤ n^2*(∑ i ∈ s, (w i)^2) - (2*n*A)*A + n*A^2 at H
    change A^2 ≤ n*(∑ i ∈ s, (w i)^2)
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left h hn₀, H]

theorem discrete_cs {T : ℝ} (hN : 0 < zeroCount T) :
    (moment 1 T)^2 ≤ (simpleCriticalZeroCount T : ℝ) * moment 2 T := by
  classical
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : (simpleSet T).Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hp, hT, ho⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hp, hT⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, ho])
  let s := hS.toFinset
  have he (q : ℕ) : moment q T = ∑ z ∈ s, ‖deriv riemannZeta z‖ ^ q := by
    let f := (simpleSet T).indicator (fun z : ℂ => ‖deriv riemannZeta z‖ ^ q)
    have hsub : Function.support f ⊆ (↑s : Set ℂ) := by
      intro z hz
      apply hS.mem_toFinset.mpr
      by_contra hn
      exact hz (by simp [f, Set.indicator, hn])
    rw [moment, finsum_mem_def]
    change (∑ᶠ z, f z) = _
    rw [finsum_eq_sum_of_support_subset f (s := s) hsub]
    exact Finset.sum_congr rfl (fun z hz => Set.indicator_of_mem (hS.mem_toFinset.mp hz) _)
  rw [he 1, he 2]
  change _ ≤ ((simpleSet T).ncard : ℝ) * _
  rw [ncard_eq_toFinset_card (simpleSet T) hS]
  simpa only [pow_one] using finite_cs s (fun z => ‖deriv riemannZeta z‖)

theorem density_of_moments {κ : ℝ}
    (hm : ∀ ε > 0, ∀ᶠ T in atTop, 0 < zeroCount T →
      0 < moment 2 T ∧ (κ - ε) * (zeroCount T : ℝ) * moment 2 T ≤ (moment 1 T)^2) :
    SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  filter_upwards [hm ε hε] with T ht
  by_cases hN : 0 < zeroCount T
  · obtain ⟨hB, hAB⟩ := ht hN
    exact (le_of_mul_le_mul_right (hAB.trans (discrete_cs hN)) hB)
  · have hz : zeroCount T = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end WeightedOccupation
```
