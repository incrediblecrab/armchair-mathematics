```lean
namespace CurvatureLine

open Complex Set Filter MeasureTheory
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
    simpa only [smul_eq_mul] using he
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
    simp only [hζ, mul_zero, zero_mul, add_zero] at hh
    convert hh using 1 <;> first | rfl | simp [Pi.mul_def, hζ]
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

end
end CurvatureLine

#check riemannZeta_def_of_ne_zero
#check Complex.Gammaℝ
#check Complex.Gammaℝ_ne_zero_of_re_pos
#check Complex.differentiableAt_Gammaℝ
```
