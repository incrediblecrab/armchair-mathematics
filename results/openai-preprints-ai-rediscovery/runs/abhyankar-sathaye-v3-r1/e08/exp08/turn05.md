```lean
open MvPolynomial

theorem normalJac_affine_change {n : ℕ} (a b : ℂ) (ha : a ≠ 0) :
    ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      ∀ i, e (X i) = C a * X i + C b := by
  let R := MvPolynomial (Fin n) ℂ
  let f : R →ₐ[ℂ] R := aeval (fun i => C a * X i + C b)
  let g : R →ₐ[ℂ] R := aeval (fun i => C a⁻¹ * (X i - C b))
  have fx (i : Fin n) : f (X i) = C a * X i + C b := aeval_X _ _
  have gx (i : Fin n) : g (X i) = C a⁻¹ * (X i - C b) := aeval_X _ _
  have fc (c : ℂ) : f (C c) = C c := f.commutes c
  have gc (c : ℂ) : g (C c) = C c := g.commutes c
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (g (X i)) = X i
    rw [gx, map_mul, fc, map_sub, fx, fc, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (X i)) = X i
    rw [fx, map_add, map_mul, gc, gc, gx, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, fx⟩

theorem normalJac_coordinate_of_linear_factor {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0)
    (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (i : Fin n) (hn : ¬ IsUnit (1 + C a * F))
    (hd : 1 + C a * F ∣ e (X i)) :
    IsCoordinate n F := by
  obtain ⟨b, hb⟩ := hd
  have hi : Irreducible (e (X i)) :=
    (MulEquiv.irreducible_iff e).mpr prime_X.irreducible
  have hu := (hi.isUnit_or_isUnit hb).resolve_left hn
  obtain ⟨hc, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  let c := b.coeff 0
  have hbc : b = C c := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc' : c ≠ 0 := isUnit_iff_ne_zero.mp hc
  obtain ⟨s, hs⟩ := normalJac_affine_change (n := n) (a⁻¹ * c⁻¹) (-a⁻¹)
    (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hc'))
  refine ⟨s.trans e, i, ?_⟩
  have ec (v : ℂ) : e (C v) = C v := e.commutes v
  have hac : (C a⁻¹ : MvPolynomial (Fin n) ℂ) * C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hcc : (C c⁻¹ : MvPolynomial (Fin n) ℂ) * C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc', map_one]
  rw [AlgEquiv.trans_apply, hs, map_add, map_mul, ec, ec, hb, hbc, map_mul, map_neg]
  linear_combination C a⁻¹ * (1 + C a * F) * hcc + F * hac

#check MvPolynomial.monomial_eq
#check MvPolynomial.as_sum
#check Prime.dvd_finset_prod_iff
#check Prime.dvd_finset_prod
#check Prime.dvd_of_dvd_pow
#check Finsupp.prod
#check MvPolynomial.pderiv
#check Derivation.leibniz
#check MvPolynomial.induction_on
#check MvPolynomial.induction_on'
```
