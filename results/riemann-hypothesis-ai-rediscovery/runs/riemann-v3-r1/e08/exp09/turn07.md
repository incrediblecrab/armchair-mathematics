```lean
open Set Filter
open scoped Topology

theorem detrend_clear_of_right_extension (h : ℂ) (hh : h.re = 0) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {z : ℂ | 1/2 < z.re})
    (hmatch : ∀ z : ℂ, 1 < z.re →
      H z = (riemannZeta (z+h+h))⁻¹ - 2 * (riemannZeta (z+h))⁻¹ + (riemannZeta z)⁻¹)
    (s : ℂ) (hs : 1/2 < s.re) (ht : s.re < 1) :
    let a := riemannZeta s
    let b := riemannZeta (s+h)
    let c := riemannZeta (s+h+h)
    H s * a * b * c = a*b - 2*a*c + b*c := by
  let F (z : ℂ) := H z * riemannZeta z * riemannZeta (z+h) * riemannZeta (z+h+h)
  let G (z : ℂ) := riemannZeta z * riemannZeta (z+h) -
    2 * riemannZeta z * riemannZeta (z+h+h) + riemannZeta (z+h) * riemannZeta (z+h+h)
  let R := {z : ℂ | 1/2 < z.re}
  let L := {z : ℂ | z.re < 1}
  let T : ℝ := min 0 (min (-h.im) (-(h.im+h.im)))
  let D := {z : ℂ | z.im < T}
  have oR : IsOpen R := isOpen_lt continuous_const Complex.continuous_re
  have oL : IsOpen L := isOpen_lt Complex.continuous_re continuous_const
  have oD : IsOpen D := isOpen_lt Complex.continuous_im continuous_const
  have cR : Convex ℝ R := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cL : Convex ℝ L := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have cD : Convex ℝ D := by
    apply convex_halfSpace_lt (f := Complex.im)
    constructor <;> intros <;> simp
  have propagate (U : Set ℂ) (ho : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ R)
      (hn : ∀ z ∈ U, z ≠ 1 ∧ z+h ≠ 1 ∧ z+h+h ≠ 1)
      (p : ℂ) (hp : p ∈ U) (he : F =ᶠ[𝓝 p] G) : EqOn F G U := by
    have ha : DifferentiableOn ℂ riemannZeta U := fun z hz =>
      (differentiableAt_riemannZeta (hn z hz).1).differentiableWithinAt
    have hb : DifferentiableOn ℂ (fun z : ℂ => riemannZeta (z+h)) U := by
      intro z hz
      exact ((differentiableAt_riemannZeta (hn z hz).2.1).comp z
        (show DifferentiableAt ℂ (fun w : ℂ => w+h) z by fun_prop)).differentiableWithinAt
    have hd : DifferentiableOn ℂ (fun z : ℂ => riemannZeta (z+h+h)) U := by
      intro z hz
      exact ((differentiableAt_riemannZeta (hn z hz).2.2).comp z
        (show DifferentiableAt ℂ (fun w : ℂ => w+h+h) z by fun_prop)).differentiableWithinAt
    have htwo : DifferentiableOn ℂ (fun _ : ℂ => (2 : ℂ)) U := differentiableOn_const
    have hf : DifferentiableOn ℂ F U := (((hH.mono hr).mul ha).mul hb).mul hd
    have hg : DifferentiableOn ℂ G U :=
      ((ha.mul hb).sub ((htwo.mul ha).mul hd)).add (hb.mul hd)
    exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hg.analyticOnNhd ho) hc.isPreconnected hp he
  have right (z : ℂ) (hz : 1 < z.re) : F z = G z := by
    have ha := riemannZeta_ne_zero_of_one_le_re hz.le
    have hb := riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (z+h).re by simpa only [Complex.add_re, hh, add_zero] using hz.le)
    have hc := riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (z+h+h).re by simpa only [Complex.add_re, hh, add_zero] using hz.le)
    dsimp only [F, G]
    rw [hmatch z hz]
    field_simp [ha,hb,hc] <;> ring
  have lowNe (z : ℂ) (hz : z ∈ R ∩ D) : z ≠ 1 ∧ z+h ≠ 1 ∧ z+h+h ≠ 1 := by
    have hlt : z.im < T := hz.2
    have t₀ : T ≤ 0 := min_le_left _ _
    have t₁ : T ≤ -h.im := (min_le_right _ _).trans (min_le_left _ _)
    have t₂ : T ≤ -(h.im+h.im) := (min_le_right _ _).trans (min_le_right _ _)
    have nz (w : ℂ) (hw : w.im < 0) : w ≠ 1 := by rintro rfl; norm_num at hw
    refine ⟨nz z (hlt.trans_le t₀), nz _ ?_, nz _ ?_⟩ <;>
      simp only [Complex.add_im] <;> linarith
  have stripNe (z : ℂ) (hz : z ∈ R ∩ L) : z ≠ 1 ∧ z+h ≠ 1 ∧ z+h+h ≠ 1 := by
    have hlt : z.re < 1 := hz.2
    have nz (w : ℂ) (hw : w.re < 1) : w ≠ 1 := by rintro rfl; norm_num at hw
    exact ⟨nz z hlt, nz _ (by simpa only [Complex.add_re, hh, add_zero] using hlt),
      nz _ (by simpa only [Complex.add_re, hh, add_zero] using hlt)⟩
  let p : ℂ := ⟨2, T-1⟩
  let q : ℂ := ⟨3/4, T-1⟩
  have hp : p ∈ R ∩ D := by
    constructor
    · change (1/2 : ℝ) < 2
      norm_num
    · change T-1 < T
      linarith
  have he : F =ᶠ[𝓝 p] G := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hpr : p ∈ {z : ℂ | 1 < z.re} := by change (1 : ℝ) < 2; norm_num
    filter_upwards [ho.mem_nhds hpr] with z hz
    exact right z hz
  have low := propagate (R ∩ D) (oR.inter oD) (cR.inter cD)
    (by intro z hz; exact hz.1) lowNe p hp he
  have hqr : q ∈ R := by change (1/2 : ℝ) < 3/4; norm_num
  have hqd : q ∈ D := by change T-1 < T; linarith
  have hql : q ∈ L := by change (3/4 : ℝ) < 1; norm_num
  have heq : F =ᶠ[𝓝 q] G := by
    filter_upwards [(oR.inter oD).mem_nhds (show q ∈ R ∩ D from ⟨hqr,hqd⟩)] with z hz
    exact low hz
  exact (propagate (R ∩ L) (oR.inter oL) (cR.inter cL)
    (by intro z hz; exact hz.1) stripNe q ⟨hqr,hql⟩ heq) (show s ∈ R ∩ L from ⟨hs,ht⟩)
```
