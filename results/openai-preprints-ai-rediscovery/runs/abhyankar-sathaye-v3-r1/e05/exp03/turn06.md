```lean
open Polynomial in
theorem pencil_two_lines_obstruction (a b d e : ℂ) (g : Polynomial ℂ)
    (hg : g.eval 0 = 1)
    (hzero : -X * C a + (-X * C b + (-X * C a)^3)^2 = -X * g)
    (hone : -X * C d + (1 - X * C e + (-X * C d)^3)^2 = (1 - X) * g) :
    False := by
  have he : g = C a - X * (C b + X^2 * C a ^ 3)^2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Polynomial.X_ne_zero (R := ℂ)))
    rw [← hzero]
    ring
  have ha : a = 1 := by simpa [he] using hg
  subst a
  have ht (t : ℂ) : -t * d + (1 - t * e + (-t * d)^3)^2 =
      (1 - t) * (1 - t * (b + t^2)^2) := by
    have hh := congrArg (Polynomial.eval t) hone
    simpa [he, mul_comm] using hh
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  linear_combination (1 / 240 : ℂ) *
    (ht 3 - ht (-3) - 4 * (ht 2 - ht (-2)) + 5 * (ht 1 - ht (-1)))

theorem pencil_no_scalar_example (A B : ℂ → ℂ → ℂ) (g : Polynomial ℂ)
    (hg : g.eval 0 = 1)
    (h : ∀ x y t : ℂ,
      (x - t * A x y) + (y - t * B x y + (x - t * A x y)^3)^2 =
      (x + (y + x^3)^2 - t) * g.eval t) : False := by
  apply pencil_two_lines_obstruction (A 0 0) (B 0 0) (A 0 1) (B 0 1) g hg <;>
    apply Polynomial.funext <;> intro t
  · simpa [mul_comm] using h 0 0 t
  · simpa [mul_comm] using h 0 1 t

#check AlgEquiv.ofAlgHom
#check MvPolynomial.aeval_X
#check MvPolynomial.algHom_ext

open MvPolynomial in
theorem pencil_obstructed_coordinate :
    IsCoordinate 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) +
      (X (1 : Fin 2) + X (0 : Fin 2)^3)^2) := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let x : R := X 0
  let y : R := X 1
  let f : R →ₐ[ℂ] R := aeval ![x + (y+x^3)^2, y+x^3]
  let g : R →ₐ[ℂ] R := aeval ![x - y^2, y - (x-y^2)^3]
  have hfg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, x, y, AlgHom.comp_apply]
  have hgf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g, x, y, AlgHom.comp_apply]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, 0, ?_⟩
  change f (X 0) = _
  simp [f, x, y]
```
