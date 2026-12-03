```lean
open scoped Topology

/-- On the critical line, a nonzero imaginary-axis crossing of the completed
Levinson auxiliary function detects a zero with nonvanishing derivative. -/
theorem levinson_regular_crossing_iff
    {s : ℂ} (hs : s.re = 1 / 2) {A : ℂ → ℂ}
    (hA : DifferentiableAt ℂ A s) (hA0 : A s ≠ 0)
    (hreal : ∀ᶠ u : ℝ in 𝓝 0,
      (A (s + (u : ℂ) * I) * riemannZeta (s + (u : ℂ) * I)).im = 0)
    {c : ℝ} (hc : c ≠ 0) (hcoef : 1 - c * (deriv A s / A s).re ≠ 0) :
    ((A s * (riemannZeta s + (c : ℂ) * deriv riemannZeta s)).re = 0 ∧
      riemannZeta s + (c : ℂ) * deriv riemannZeta s ≠ 0) ↔
      IsNontrivialZero s ∧ deriv riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he] at hs
    norm_num at hs
  have hz : DifferentiableAt ℂ riemannZeta s := by
    first
    | exact differentiableAt_riemannZeta hs1
    | exact differentiableAt_riemannZeta s hs1
    | fun_prop (disch := assumption)
  let d := deriv A s * riemannZeta s + A s * deriv riemannZeta s
  have hp : HasDerivAt (fun z => A z * riemannZeta z) d s := by
    convert hA.hasDerivAt.mul hz.hasDerivAt using 1 <;> dsimp [d] <;> ring
  have hl : HasDerivAt (fun w : ℂ => s + w * I) I 0 := by
    simpa [id] using (((hasDerivAt_id (0 : ℂ)).mul_const I).const_add s)
  have hp' : HasDerivAt (fun z => A z * riemannZeta z) d (s + (0 : ℂ) * I) := by
    simpa only [zero_mul, add_zero] using hp
  have hd : HasDerivAt
      (fun w : ℂ => A (s + w * I) * riemannZeta (s + w * I)) (d * I) 0 := by
    convert hp'.comp (0 : ℂ) hl using 1 <;> ring
  have hi : HasDerivAt
      (fun u : ℝ => (A (s + (u : ℂ) * I) * riemannZeta (s + (u : ℂ) * I)).im)
      (d * I).im 0 := by
    first
    | exact hd.comp_ofReal.im
    | exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.comp_ofReal
    | simpa [Complex.mul_re] using (hd.const_mul (-I)).real_of_complex
  have hi0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (d * I).im 0 :=
    hi.congr_of_eventuallyEq hreal.symm
  have hdre : d.re = 0 := by
    simpa [Complex.mul_im] using hi0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have him : (A s * riemannZeta s).im = 0 := by
    simpa using hreal.self_of_nhds
  have hratio : deriv A s * riemannZeta s =
      (deriv A s / A s) * (A s * riemannZeta s) := by
    field_simp [hA0] <;> ring
  have hrel : (deriv A s / A s).re * (A s * riemannZeta s).re +
      (A s * deriv riemannZeta s).re = 0 := by
    simpa only [d, hratio, Complex.add_re,
      Complex.mul_re (deriv A s / A s) (A s * riemannZeta s), him,
      mul_zero, sub_zero] using hdre
  have haux : (A s * (riemannZeta s + (c : ℂ) * deriv riemannZeta s)).re =
      (1 - c * (deriv A s / A s).re) * (A s * riemannZeta s).re := by
    rw [mul_add, show A s * ((c : ℂ) * deriv riemannZeta s) =
      (c : ℂ) * (A s * deriv riemannZeta s) by ring, Complex.add_re,
      Complex.mul_re (c : ℂ) (A s * deriv riemannZeta s)]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination c * hrel
  constructor
  · rintro ⟨hr, hv⟩
    rw [haux] at hr
    have hr' := (mul_eq_zero.mp hr).resolve_left hcoef
    have hprod : A s * riemannZeta s = 0 :=
      Complex.ext (by simpa using hr') (by simpa using him)
    have hzero := (mul_eq_zero.mp hprod).resolve_left hA0
    refine ⟨⟨hzero, by rw [hs]; norm_num, by rw [hs]; norm_num⟩, ?_⟩
    intro hder
    exact hv (by simp [hzero, hder])
  · rintro ⟨⟨hzero, _, _⟩, hder⟩
    refine ⟨by simp [haux, hzero], ?_⟩
    rw [hzero, zero_add]
    exact mul_ne_zero (by exact_mod_cast hc) hder
```
