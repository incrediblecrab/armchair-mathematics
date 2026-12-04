```lean
namespace ContourTest

noncomputable def F : Polynomial ℂ :=
  (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) *
    (Polynomial.X ^ 2 + 1)

def p (a : Fin 5 → ℝ) (z : ℂ) : ℂ :=
  (a 0 : ℂ) + z * ((a 1 : ℂ) + z * ((a 2 : ℂ) + z * ((a 3 : ℂ) + z * (a 4 : ℂ))))

noncomputable def residueSum (a : Fin 5 → ℝ) : ℝ :=
  let q := fun z : ℂ => (p a z * F.derivative.eval z) ^ 2
  (q 1 + q 2 + q 3 + q Complex.I + q (-Complex.I)).re

def coords (a : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![4 * (a 0 + a 1 + a 2 + a 3 + a 4),
    -5 * (a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3 + 16 * a 4),
    20 * (a 0 + 3 * a 1 + 9 * a 2 + 27 * a 3 + 81 * a 4),
    -20 * (a 0 - a 2 + a 4), -20 * (a 1 - a 3)]

def coordMap : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := coords
  map_add' a b := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring
  map_smul' t a := by funext i; fin_cases i <;> simp [coords, Fin.isValue] <;> ring

theorem coordMap_injective : Function.Injective coordMap := by
  intro a b h
  have he (i : Fin 5) : coords a i = coords b i := congrFun h i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  norm_num [coords, Fin.isValue] at h0 h1 h2 h3 h4
  have hall : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4]
  obtain ⟨e0, e1, e2, e3, e4⟩ := hall
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

theorem test_diagonalization :
    ∃ e : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ a,
      residueSum a = (e a 0)^2 + (e a 1)^2 + (e a 2)^2 +
        2 * (e a 3)^2 - 2 * (e a 4)^2 := by
  have hs : Function.Surjective coordMap :=
    LinearMap.injective_iff_surjective.mp coordMap_injective
  refine ⟨LinearEquiv.ofBijective coordMap ⟨coordMap_injective, hs⟩, ?_⟩
  intro a
  change residueSum a = (coords a 0)^2 + (coords a 1)^2 + (coords a 2)^2 +
    2 * (coords a 3)^2 - 2 * (coords a 4)^2
  have hd : F.derivative.eval 1 = 4 ∧ F.derivative.eval 2 = -5 ∧
      F.derivative.eval 3 = 20 ∧ F.derivative.eval Complex.I = -20 ∧
      F.derivative.eval (-Complex.I) = -20 := by
    norm_num [F, pow_two, Polynomial.derivative_mul, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
  obtain ⟨h1, h2, h3, hi, hni⟩ := hd
  norm_num [residueSum, h1, h2, h3, hi, hni, coords, Fin.isValue, p, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

end ContourTest
```
