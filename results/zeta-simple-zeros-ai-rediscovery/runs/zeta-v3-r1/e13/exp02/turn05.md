```lean
namespace SignedCurvature

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

def squash (L v : ℝ) : ℝ := v / Real.sqrt (L^2 + v^2)

theorem abs_squash_le_one {L : ℝ} (hL : 0 < L) (v : ℝ) :
    |squash L v| ≤ 1 := by
  have hr : 0 < Real.sqrt (L^2 + v^2) := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hL) (sq_nonneg v))
  rw [squash, abs_div, abs_of_pos hr, div_le_one hr, ← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg L))

theorem signed_piece {a b s : ℝ} (hab : a ≤ b) {F W D : ℝ → ℝ}
    (hs : ∀ x ∈ Ioo a b, Real.sign (F x) = s)
    (hW : ∀ x, HasDerivAt W (D x) x) (hD : Continuous D) :
    (∫ x in a..b, Real.sign (F x) * D x) = s * (W b - W a) := by
  calc
    _ = ∫ x in a..b, s * D x := by
      simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hs x hx])
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
          (hD.intervalIntegrable a b)]

theorem telescope (s w : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n+1), s i * (w (i+1) - w i)) =
      s 0 * w 0 - s n * w (n+1) +
        ∑ i ∈ Finset.range n, (s (i+1) - s i) * w (i+1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

theorem jump {F : ℝ → ℝ} {a r b sl sr d : ℝ} (L : ℝ)
    (ha : a < r) (hb : r < b) (hz : F r = 0) (hd : HasDerivAt F d r)
    (hl : ∀ x ∈ Ioo a r, Real.sign (F x) = sl)
    (hr : ∀ x ∈ Ioo r b, Real.sign (F x) = sr) :
    (sr - sl) * squash L d = 2 * squash L |d| := by
  by_cases h0 : d = 0
  · simp [h0, squash]
  have ht : Tendsto (fun x => d * slope F r x) (𝓝[≠] r) (𝓝 (d*d)) :=
    tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hd)
  have he := ht.eventually (lt_mem_nhds (mul_self_pos.mpr h0))
  have hlf : 𝓝[<] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun _ hx => ne_of_lt hx)
  have hrf : 𝓝[>] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have h₁ : ∀ᶠ x in 𝓝[<] r, x < r := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x in 𝓝[<] r, a < x := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ y in 𝓝[>] r, r < y := self_mem_nhdsWithin
  have h₄ : ∀ᶠ y in 𝓝[>] r, y < b := (gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hxr, hax⟩ := ((he.filter_mono hlf).and (h₁.and h₂)).exists
  obtain ⟨y, hy, hry, hyb⟩ := ((he.filter_mono hrf).and (h₃.and h₄)).exists
  change 0 < d * slope F r x at hx
  change 0 < d * slope F r y at hy
  have hpx := mul_neg_of_pos_of_neg hx (sub_neg.mpr hxr)
  have hpy := mul_pos hy (sub_pos.mpr hry)
  rw [mul_assoc, slope_def_field, hz, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hxr.ne)] at hpx
  rw [mul_assoc, slope_def_field, hz, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hry.ne')] at hpy
  rw [← hl x ⟨hax,hxr⟩, ← hr y ⟨hry,hyb⟩]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hfx : 0 < F x := by rcases mul_neg_iff.mp hpx with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    have hfy : F y < 0 := by rcases mul_pos_iff.mp hpy with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    simp [Real.sign_of_pos hfx, Real.sign_of_neg hfy, abs_of_neg hn, squash] <;> ring
  · have hfx : F x < 0 := by rcases mul_neg_iff.mp hpx with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    have hfy : 0 < F y := by rcases mul_pos_iff.mp hpy with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    rw [Real.sign_of_neg hfx, Real.sign_of_pos hfy, abs_of_pos hp]
    ring

theorem mesh_identity (n : ℕ) (u s : ℕ → ℝ) (L : ℝ) (F V φ D : ℝ → ℝ)
    (hu : ∀ i < n+1, u i < u (i+1))
    (hz : ∀ i < n, F (u (i+1)) = 0)
    (hs : ∀ i < n+1, ∀ x ∈ Ioo (u i) (u (i+1)), Real.sign (F x) = s i)
    (hF : ∀ x, HasDerivAt F (V x) x)
    (hW : ∀ x, HasDerivAt (fun t => φ t * squash L (V t)) (D x) x)
    (hD : Continuous D)
    (hint : ∀ i < n+1,
      IntervalIntegrable (fun x => Real.sign (F x) * D x) volume (u i) (u (i+1)))
    (ha : φ (u 0) = 0) (hb : φ (u (n+1)) = 0) :
    -(∫ x in u 0..u (n+1), Real.sign (F x) * D x) =
      2 * ∑ i ∈ Finset.range n, φ (u (i+1)) * squash L |V (u (i+1))| := by
  let W := fun x => φ x * squash L (V x)
  have hparts : (∫ x in u 0..u (n+1), Real.sign (F x) * D x) =
      ∑ i ∈ Finset.range (n+1), s i * (W (u (i+1)) - W (u i)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact signed_piece (hu i hi').le (hs i hi') hW hD
  rw [hparts, telescope s (fun i => W (u i)) n]
  simp only [W, ha, hb, zero_mul, mul_zero, sub_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hj := jump L (hu i (by omega)) (hu (i+1) (by omega)) (hz i hi')
    (hF (u (i+1))) (hs i (by omega)) (hs (i+1) (by omega))
  linear_combination φ (u (i+1)) * hj

end
end SignedCurvature

namespace CurvatureLine

open Complex Set Filter MeasureTheory SignedCurvature
open scoped Topology

noncomputable section

def line (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 / 2 := by simp [line]
@[simp] theorem line_im (t : ℝ) : (line t).im = t := by simp [line]

theorem analytic_line (t : ℝ) : AnalyticAt ℂ riemannZeta (line t) := by
  have hn : line t ≠ 1 := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he : ∀ᶠ z in 𝓝 (line t), z ∈ ({1} : Set ℂ)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hn
  filter_upwards [he] with z hz
  exact differentiableAt_riemannZeta hz

theorem order_one_of_regular_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hd : deriv f z ≠ 0) :
    analyticOrderAt f z = 1 := by
  have ht : analyticOrderAt f z ≠ ⊤ := by
    intro h
    have he : f =ᶠ[𝓝 z] (fun _ => 0) := analyticOrderAt_eq_top.mp h
    exact hd (by simpa using he.deriv.eq_of_nhds)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℕ∞) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp ht
  obtain ⟨g, hg, hu, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm.symm
  have he' : f =ᶠ[𝓝 z] (fun w => (w-z)^m * g w) := by
    filter_upwards [he] with w hw
    simpa only [smul_eq_mul] using hw
  cases m with
  | zero =>
    exact False.elim (hu (by simpa [hz] using he'.eq_of_nhds.symm))
  | succ k =>
    cases k with
    | zero => simpa using hm.symm
    | succ k =>
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (k+1) hg hu
      exact False.elim (hd (by simpa using (he'.deriv.trans hb).eq_of_nhds))

theorem phase_regular_zero {F : ℝ → ℝ} {P : ℝ → ℂ} {t v : ℝ}
    (he : ∀ x, (F x : ℂ) = P x * riemannZeta (line x))
    (hP : DifferentiableAt ℝ P t) (hunit : P t ≠ 0)
    (hF : HasDerivAt F v t) (hz : F t = 0) (hv : v ≠ 0) :
    IsNontrivialZero (line t) ∧ analyticOrderAt riemannZeta (line t) = 1 := by
  have hpz : P t * riemannZeta (line t) = 0 := by rw [← he, hz]; rfl
  have hζ := (mul_eq_zero.mp hpz).resolve_left hunit
  refine ⟨⟨hζ, by rw [line_re]; norm_num, by rw [line_re]; norm_num⟩,
    order_one_of_regular_zero (analytic_line t) hζ ?_⟩
  intro hd
  have hzero : HasFDerivAt riemannZeta (0 : ℂ →L[ℂ] ℂ) (line t) := by
    simpa [hd] using (analytic_line t).differentiableAt.hasDerivAt.hasFDerivAt
  have hl : DifferentiableAt ℝ line t := by unfold line; fun_prop
  have hc : HasDerivAt (fun x => riemannZeta (line x)) 0 t := by
    simpa [Function.comp_def] using
      (((hzero.restrictScalars ℝ).comp t hl.hasFDerivAt).hasDerivAt)
  have hprod : HasDerivAt (fun x => P x * riemannZeta (line x)) 0 t := by
    have hh := hP.hasDerivAt.mul hc
    simp only [hζ, mul_zero, add_zero] at hh
    convert hh using 1
  have hcast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hF
  have heq : Complex.ofRealCLM ∘ F = fun x => P x * riemannZeta (line x) := funext he
  rw [heq] at hcast
  exact hv (Complex.ofReal_eq_zero.mp (hcast.unique hprod))

def selected (T : ℝ) : Set ℂ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
    analyticOrderAt riemannZeta ρ = 1}

theorem finite_selected (T : ℝ) : (selected T).Finite := by
  let K := line '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image (show Continuous line by unfold line; fun_prop)
  have hA : AnalyticOnNhd ℂ riemannZeta K := by
    rintro z ⟨t, _, rfl⟩
    exact analytic_line t
  apply ((MeromorphicOn.divisor riemannZeta K).finiteSupport hK).subset
  intro ρ hρ
  obtain ⟨_, hre, hpos, hle, hord⟩ := hρ
  have hm : ρ ∈ K := ⟨ρ.im, ⟨hpos.le, hle⟩,
    Complex.ext ((line_re _).trans hre.symm) (line_im _)⟩
  change MeromorphicOn.divisor riemannZeta K ρ ≠ 0
  rw [hA.meromorphicOn.divisor_apply hm, (hA ρ hm).meromorphicOrderAt_eq, hord]
  norm_num

theorem weighted_mesh_le_count {n : ℕ} {u : ℕ → ℝ} {T : ℝ}
    {F V w : ℝ → ℝ} {P : ℝ → ℂ}
    (hu : StrictMono u) (ha : 0 ≤ u 0) (hb : u (n+1) ≤ T)
    (he : ∀ x, (F x : ℂ) = P x * riemannZeta (line x))
    (hP : Differentiable ℝ P) (hunit : ∀ t, P t ≠ 0)
    (hF : ∀ x, HasDerivAt F (V x) x)
    (hz : ∀ i < n, F (u (i+1)) = 0)
    (hw : ∀ t, w t ≤ 1) (hw₀ : ∀ t, V t = 0 → w t = 0) :
    ∑ i ∈ Finset.range n, w (u (i+1)) ≤ (simpleCriticalZeroCount T : ℝ) := by
  classical
  let A := (Finset.range n).filter (fun i => V (u (i+1)) ≠ 0)
  let f := fun i : ℕ => line (u (i+1))
  have hi : Function.Injective f := by
    intro i j hij
    have h := congrArg Complex.im hij
    simp only [f, line_im] at h
    exact Nat.succ.inj (hu.injective h)
  have hS := finite_selected T
  have hsub : A.image f ⊆ hS.toFinset := by
    intro ρ hρ
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨hir, hv⟩ := Finset.mem_filter.mp hiA
    have hin := Finset.mem_range.mp hir
    have hh := phase_regular_zero he (hP _) (hunit _) (hF _) (hz i hin) hv
    apply hS.mem_toFinset.mpr
    exact ⟨hh.1, line_re _, (line_im _).symm ▸ ha.trans_lt (hu (Nat.zero_lt_succ i)),
      (line_im _).symm ▸ (hu.monotone (show i+1 ≤ n+1 by omega)).trans hb, hh.2⟩
  have hcard : A.card ≤ simpleCriticalZeroCount T := by
    change A.card ≤ (selected T).ncard
    rw [ncard_eq_toFinset_card _ hS, ← Finset.card_image_of_injective A hi]
    exact Finset.card_le_card hsub
  calc
    _ ≤ ∑ i ∈ Finset.range n, if V (u (i+1)) ≠ 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : V (u (i+1)) = 0
      · simp [h, hw₀ _ h]
      · simpa [h] using hw (u (i+1))
    _ = (A.card : ℝ) := by rw [← Finset.sum_filter]; simp [A]
    _ ≤ _ := by exact_mod_cast hcard

theorem integral_le_count {n : ℕ} {u s : ℕ → ℝ} {T L : ℝ}
    {F V φ D : ℝ → ℝ} {P : ℝ → ℂ}
    (hu : StrictMono u) (ha : 0 ≤ u 0) (hb : u (n+1) ≤ T)
    (he : ∀ x, (F x : ℂ) = P x * riemannZeta (line x))
    (hP : Differentiable ℝ P) (hunit : ∀ t, P t ≠ 0)
    (hL : 0 < L) (hφ : ∀ x, φ x ∈ Icc 0 1)
    (hz : ∀ i < n, F (u (i+1)) = 0)
    (hs : ∀ i < n+1, ∀ x ∈ Ioo (u i) (u (i+1)), Real.sign (F x) = s i)
    (hF : ∀ x, HasDerivAt F (V x) x)
    (hW : ∀ x, HasDerivAt (fun t => φ t * squash L (V t)) (D x) x)
    (hD : Continuous D)
    (hint : ∀ i < n+1, IntervalIntegrable (fun x => Real.sign (F x) * D x)
      volume (u i) (u (i+1)))
    (hleft : φ (u 0) = 0) (hright : φ (u (n+1)) = 0) :
    -(∫ x in u 0..u (n+1), Real.sign (F x) * D x) ≤
      2 * (simpleCriticalZeroCount T : ℝ) := by
  rw [mesh_identity n u s L F V φ D (fun i _ => hu (Nat.lt_succ_self i))
    hz hs hF hW hD hint hleft hright]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply weighted_mesh_le_count (w := fun t => φ t * squash L |V t|)
    hu ha hb he hP hunit hF hz
  · intro t
    have hg := (le_abs_self (squash L |V t|)).trans (abs_squash_le_one hL _)
    calc
      _ ≤ φ t * 1 := mul_le_mul_of_nonneg_left hg (hφ t).1
      _ ≤ 1 := by simpa using (hφ t).2
  · intro t ht
    simp [ht, squash]

def realCompleted (t : ℝ) : ℝ := (completedRiemannZeta (line t)).re

theorem realCompleted_spec (t : ℝ) :
    (realCompleted t : ℂ) = completedRiemannZeta (line t) := by
  have hc : (starRingEnd ℂ) (line t) = 1 - line t := by
    apply Complex.ext <;> simp <;> ring
  have H := completedRiemannZeta_conj (line t)
  rw [hc, completedRiemannZeta_one_sub] at H
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im H
    simp only [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

def gammaLine (t : ℝ) : ℂ := (line t).Gammaℝ

theorem gammaLine_ne (t : ℝ) : gammaLine t ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by rw [line_re]; norm_num)

theorem realCompleted_factor (t : ℝ) :
    (realCompleted t : ℂ) = gammaLine t * riemannZeta (line t) := by
  have hne : line t ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  rw [realCompleted_spec, riemannZeta_def_of_ne_zero hne, mul_comm]
  exact (div_mul_cancel₀ _ (gammaLine_ne t)).symm

def hardy (t : ℝ) : ℝ := realCompleted t / ‖gammaLine t‖
def phase (t : ℝ) : ℂ := gammaLine t / (‖gammaLine t‖ : ℂ)

theorem hardy_factor (t : ℝ) : (hardy t : ℂ) = phase t * riemannZeta (line t) := by
  simp only [hardy, Complex.ofReal_div, realCompleted_factor, phase, div_eq_mul_inv]
  ring

theorem phase_ne (t : ℝ) : phase t ≠ 0 :=
  div_ne_zero (gammaLine_ne t) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gammaLine_ne t)))

theorem hardy_mesh_bound {n : ℕ} {u s : ℕ → ℝ} {T L : ℝ} {V φ D : ℝ → ℝ}
    (hP : Differentiable ℝ phase)
    (hu : StrictMono u) (ha : 0 ≤ u 0) (hb : u (n+1) ≤ T)
    (hL : 0 < L) (hφ : ∀ x, φ x ∈ Icc 0 1)
    (hz : ∀ i < n, hardy (u (i+1)) = 0)
    (hs : ∀ i < n+1, ∀ x ∈ Ioo (u i) (u (i+1)), Real.sign (hardy x) = s i)
    (hF : ∀ x, HasDerivAt hardy (V x) x)
    (hW : ∀ x, HasDerivAt (fun t => φ t * squash L (V t)) (D x) x)
    (hD : Continuous D)
    (hint : ∀ i < n+1, IntervalIntegrable (fun x => Real.sign (hardy x) * D x)
      volume (u i) (u (i+1)))
    (hleft : φ (u 0) = 0) (hright : φ (u (n+1)) = 0) :
    -(∫ x in u 0..u (n+1), Real.sign (hardy x) * D x) ≤
      2 * (simpleCriticalZeroCount T : ℝ) :=
  integral_le_count hu ha hb hardy_factor hP phase_ne hL hφ hz hs hF hW hD hint hleft hright

theorem phase_diff_of_gamma (hγ : Differentiable ℝ gammaLine) :
    Differentiable ℝ phase := by
  intro t
  have hn : DifferentiableAt ℝ (fun x => ‖gammaLine x‖) t := (hγ t).norm (gammaLine_ne t)
  have hd : DifferentiableAt ℝ (fun x => (‖gammaLine x‖ : ℂ)) t :=
    Complex.ofRealCLM.differentiableAt.comp t hn
  exact (hγ t).div hd (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gammaLine_ne t)))

theorem gammaLine_diff : Differentiable ℝ gammaLine := by
  intro t
  let s := line t
  have hp : (0 : ℝ) < s.re := by simp [s]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : ∀ m : ℕ, s/2 ≠ -(m : ℂ) := by
    intro m he
    have hpos : 0 < (s/2).re := by
      first | simpa using half_pos hp | norm_num [Complex.div_re, Complex.normSq_apply] <;> positivity
    have hle : (s/2).re ≤ 0 := by rw [he]; simp
    linarith
  have hg : DifferentiableAt ℂ Complex.Gamma (s/2) := by
    first
    | exact Complex.differentiableAt_Gamma _ hn
    | exact Complex.differentiableAt_Gamma hn
    | apply Complex.differentiableAt_Gamma <;> assumption
    | exact?
  have hR : DifferentiableAt ℂ Complex.Gammaℝ s := by
    unfold Complex.Gammaℝ
    apply DifferentiableAt.mul
    · fun_prop (disch := first | exact hπ | positivity | simp [hπ, Complex.slitPlane, Real.pi_pos])
    · apply DifferentiableAt.comp s hg
      fun_prop
  have hl : DifferentiableAt ℝ line t := by unfold line; fun_prop
  exact (hR.restrictScalars ℝ).comp t hl

theorem phase_diff : Differentiable ℝ phase := phase_diff_of_gamma gammaLine_diff

end
end CurvatureLine
```
