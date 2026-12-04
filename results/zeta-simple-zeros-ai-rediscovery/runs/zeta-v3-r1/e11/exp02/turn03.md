```lean
namespace ClippedRootTransfer

open Filter Topology

theorem remove_weight {Z W : ℝ → ℝ} {r : ℝ}
    (hZ : DifferentiableAt ℝ Z r) (hW : DifferentiableAt ℝ W r)
    (hw : ∀ t, 0 ≤ W t)
    (hzero : Z r * W r = 0)
    (hs : deriv (fun t => Z t * W t) r ≠ 0) :
    Z r = 0 ∧ deriv Z r ≠ 0 := by
  have hp := (hZ.hasDerivAt.mul hW.hasDerivAt).deriv
  have hn : W r ≠ 0 := by
    intro he
    have hm : IsLocalMin W r := Filter.Eventually.of_forall (fun t => he ▸ hw t)
    have hwd : deriv W r = 0 := by
      first | exact hm.deriv_eq_zero | exact hm.deriv_eq_zero hW
    exact hs (by simpa [he, hwd] using hp)
  have hz := (mul_eq_zero.mp hzero).resolve_right hn
  refine ⟨hz, ?_⟩
  intro hd
  exact hs (by simpa [hz, hd] using hp)

theorem order_one {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z = 0) (hd : deriv f z ≠ 0) : analyticOrderAt f z = 1 := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    have he := (analyticOrderAt_eq_top.mp ht).deriv.eq_of_nhds
    exact hd (by simpa using he)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  cases k with
  | zero =>
    have ho : analyticOrderAt f z = 0 := by simpa using hk.symm
    exact ((analyticOrderAt_eq_zero.mp ho).elim (fun h => h hf) (fun h => h hz)).elim
  | succ k =>
    cases k with
    | zero => simpa using hk.symm
    | succ k =>
      obtain ⟨g, hg, hu, he⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
      simp only [smul_eq_mul] at he
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (k+1) hg hu
      have he' := (he.deriv.trans hb).eq_of_nhds
      exact (hd (by simpa using he')).elim

theorem order_one_along {f : ℂ → ℂ} {γ U : ℝ → ℂ} {Z : ℝ → ℝ} {r : ℝ}
    (hf : AnalyticAt ℂ f (γ r)) (hγ : DifferentiableAt ℝ γ r)
    (hU : DifferentiableAt ℝ U r) (hu : U r ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * f (γ t)) (hz : Z r = 0)
    (hs : deriv Z r ≠ 0) :
    f (γ r) = 0 ∧ analyticOrderAt f (γ r) = 1 := by
  have hprod : U r * f (γ r) = 0 := by rw [← he, hz]; simp
  have hzero := (mul_eq_zero.mp hprod).resolve_left hu
  refine ⟨hzero, order_one hf hzero ?_⟩
  intro hflat
  have hd : HasDerivAt f 0 (γ r) := hflat ▸ hf.differentiableAt.hasDerivAt
  have hC : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ) (γ r) := by simpa using hd.hasFDerivAt
  have hR : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) (γ r) := by simpa using hC.restrictScalars ℝ
  have hh : HasDerivAt (fun t => f (γ t)) 0 r := by
    simpa using hR.comp_hasDerivAt r hγ.hasDerivAt
  have hmul : HasDerivAt (fun t => U t * f (γ t)) 0 r := by
    simpa [hzero] using hU.hasDerivAt.mul hh
  have hre : HasDerivAt (fun t => (U t * f (γ t)).re) 0 r := by
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hmul
  have hfun : (fun t => (U t * f (γ t)).re) = Z := by
    funext t
    rw [← he]
    rfl
  rw [hfun] at hre
  exact hs hre.deriv

noncomputable def line (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 / 2 := by norm_num [line]
@[simp] theorem line_im (t : ℝ) : (line t).im = t := by simp [line]

theorem mollified_line_root {Z W : ℝ → ℝ} {U : ℝ → ℂ} {r : ℝ}
    (hZ : DifferentiableAt ℝ Z r) (hW : DifferentiableAt ℝ W r)
    (hw : ∀ t, 0 ≤ W t) (hU : DifferentiableAt ℝ U r) (hu : U r ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * riemannZeta (line t))
    (hzero : Z r * W r = 0) (hs : deriv (fun t => Z t * W t) r ≠ 0) :
    IsNontrivialZero (line r) ∧ analyticOrderAt riemannZeta (line r) = 1 := by
  have hne : line r ≠ 1 := by
    intro H
    have hr := congrArg Complex.re H
    norm_num at hr
  have ha : AnalyticAt ℂ riemannZeta (line r) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hmem : (line r) ∈ ({1} : Set ℂ)ᶜ := hne
    filter_upwards [isOpen_compl_singleton.mem_nhds hmem] with z hz
    exact differentiableAt_riemannZeta hz
  obtain ⟨hz, hd⟩ := remove_weight hZ hW hw hzero hs
  obtain ⟨hζ, ho⟩ := order_one_along ha (show DifferentiableAt ℝ line r by
    unfold line; fun_prop) hU hu he hz hd
  exact ⟨⟨hζ, by norm_num, by norm_num⟩, ho⟩

end ClippedRootTransfer
```
