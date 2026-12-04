```lean
namespace PlaneFiberEndpoint

abbrev Plane := MvPolynomial (Fin 2) ℂ

def HasLineFiber (g : Plane) : Prop :=
  ∃ (c : ℂ) (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ ∧
    ∀ f, φ f = 0 ↔ g - MvPolynomial.C c ∣ f

def EmbeddedLineStraightening : Prop :=
  ∀ (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ →
    ∃ E : Plane ≃ₐ[ℂ] Polynomial (Polynomial ℂ),
      ∀ f, φ f = 0 ↔ Polynomial.X ∣ E f

private theorem affineCoordinate {R : Type} [CommRing R] [IsDomain R]
    (p : Polynomial R) (c : R)
    (h₁ : Polynomial.X ∣ p - Polynomial.C c)
    (h₂ : p - Polynomial.C c ∣ Polynomial.X) :
    ∃ D : Polynomial R ≃ₐ[R] Polynomial R, D Polynomial.X = p := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial R) ≠ 0)
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hd := congrArg Polynomial.natDegree huv
  rw [Polynomial.natDegree_mul hu0 hv0, Polynomial.natDegree_one] at hd
  have hconst (w : Polynomial R) (hw : w.natDegree = 0) :
      Polynomial.C (w.coeff 0) = w := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      have hz : w.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  let a := u.coeff 0
  let b := v.coeff 0
  have hua : Polynomial.C a = u := hconst u (by omega)
  have hvb : Polynomial.C b = v := hconst v (by omega)
  have hab : Polynomial.C a * Polynomial.C b = (1 : Polynomial R) := by
    rw [hua, hvb, huv]
  have hp : p = Polynomial.C c + Polynomial.X * Polynomial.C a := by
    rw [hua]
    linear_combination hu
  let t : Polynomial R := (Polynomial.X - Polynomial.C c) * Polynomial.C b
  let F : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval p
  let G : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval t
  have fx : F Polynomial.X = p := Polynomial.aeval_X _
  have gx : G Polynomial.X = t := Polynomial.aeval_X _
  have fc (r : R) : F (Polynomial.C r) = Polynomial.C r := F.commutes r
  have gc (r : R) : G (Polynomial.C r) = Polynomial.C r := G.commutes r
  have ft : F t = Polynomial.X := by
    simp only [t, map_mul, map_sub, fx, fc]
    rw [hp]
    linear_combination Polynomial.X * hab
  have gp : G p = Polynomial.X := by
    rw [hp]
    simp only [map_add, map_mul, gx, gc, t]
    linear_combination (Polynomial.X - Polynomial.C c) * hab
  have onX (J K : Polynomial R →ₐ[R] Polynomial R)
      (h : J (K Polynomial.X) = Polynomial.X) :
      J.comp K = AlgHom.id R (Polynomial R) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      change J (K (Polynomial.C r)) = Polynomial.C r
      exact (congrArg J (K.commutes r)).trans (J.commutes r)
    · exact h
  exact ⟨AlgEquiv.ofAlgHom F G (onX F G (by rw [gx, ft]))
    (onX G F (by rw [fx, gp])), fx⟩

theorem coordinate_of_line_fiber (g : Plane) (hf : HasLineFiber g)
    (hAMS : EmbeddedLineStraightening) :
    ∃ E : Plane ≃ₐ[ℂ] Polynomial (Polynomial ℂ), E g = Polynomial.X := by
  obtain ⟨c, φ, hs, hker⟩ := hf
  obtain ⟨E, hE⟩ := hAMS φ hs
  let b : Polynomial ℂ := Polynomial.C c
  have hc : E (MvPolynomial.C c) = Polynomial.C b := E.commutes c
  have he : E (g - MvPolynomial.C c) = E g - Polynomial.C b := by rw [map_sub, hc]
  have h₁ : Polynomial.X ∣ E g - Polynomial.C b := by
    rw [← he]
    exact (hE _).mp ((hker _).mpr (dvd_refl _))
  have h₂ : E g - Polynomial.C b ∣ Polynomial.X := by
    have hz : φ (E.symm Polynomial.X) = 0 := (hE _).mpr (by simp)
    obtain ⟨u, hu⟩ := (hker _).mp hz
    refine ⟨E u, ?_⟩
    simpa only [E.apply_symm_apply, map_mul, he] using congrArg E hu
  obtain ⟨D, hD⟩ := affineCoordinate (E g) b h₁ h₂
  refine ⟨E.trans (D.symm.restrictScalars ℂ), ?_⟩
  change D.symm (E g) = Polynomial.X
  rw [← hD, D.symm_apply_apply]

end PlaneFiberEndpoint
```
