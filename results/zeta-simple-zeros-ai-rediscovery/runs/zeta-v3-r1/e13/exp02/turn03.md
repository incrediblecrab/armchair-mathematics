```lean
namespace CurvatureLine

open Complex Set Filter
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
    have he := (analyticOrderAt_eq_top.mp h).deriv.eq_of_nhds
    exact hd (by simpa using he)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℕ∞) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp ht
  obtain ⟨g, hg, hu, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm.symm
  simp only [smul_eq_mul] at he
  cases m with
  | zero =>
    exact False.elim (hu (by simpa [hz] using he.eq_of_nhds.symm))
  | succ k =>
    cases k with
    | zero => simpa using hm.symm
    | succ k =>
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (k+1) hg hu
      exact False.elim (hd (by simpa using (he.deriv.trans hb).eq_of_nhds))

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
    simpa [hζ] using hP.hasDerivAt.mul hc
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

end
end CurvatureLine

#find completedRiemannZeta (1 - _) = _
#find completedRiemannZeta ((starRingEnd ℂ) _) = _
#find riemannZeta ((starRingEnd ℂ) _) = _
#find completedRiemannZeta _ = _ * riemannZeta _
```
