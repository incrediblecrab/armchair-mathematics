```lean
open MvPolynomial

abbrev DeckAut := Problem.RepairPlane ≃ₐ[ℂ] Problem.RepairPlane

noncomputable def deckJacScalar (e : DeckAut) : ℂ :=
  constantCoeff (Problem.repairMinor (e (X 0)) (e (X 1)))

theorem deckJacScalar_spec (e : DeckAut) :
    Problem.repairMinor (e (X 0)) (e (X 1)) = C (deckJacScalar e) ∧
    deckJacScalar e ≠ 0 := by
  obtain ⟨a, ha, he⟩ := Problem.repair_automorphism_minor e
  simpa [deckJacScalar, he] using (show C a = (C a : Problem.RepairPlane) ∧ a ≠ 0 from ⟨rfl, ha⟩)

noncomputable def deckJacCharacter : DeckAut →* ℂ where
  toFun := deckJacScalar
  map_one' := by simp [deckJacScalar, Problem.repairMinor, MvPolynomial.pderiv_X]
  map_mul' e f := by
    have H := Problem.repair_minor_change (pderiv 0) (pderiv 1) e.toAlgHom
      (f (X 0)) (f (X 1))
    change Problem.repairMinor ((e * f) (X 0)) ((e * f) (X 1)) =
      e (Problem.repairMinor (f (X 0)) (f (X 1))) *
        Problem.repairMinor (e (X 0)) (e (X 1)) at H
    rw [(deckJacScalar_spec (e * f)).1, (deckJacScalar_spec f).1, (deckJacScalar_spec e).1,
      show e (C (deckJacScalar f)) = C (deckJacScalar f) from e.commutes _] at H
    simpa [mul_comm] using congrArg (constantCoeff (σ := Fin 2) (R := ℂ)) H

theorem deck_minor_scaled (a b : ℂ) (p q : Problem.RepairPlane) :
    Problem.repairMinor (C a * p) (C b * q) = C (a*b) * Problem.repairMinor p q := by
  simp [Problem.repairMinor, Derivation.leibniz, smul_eq_mul] <;> ring

theorem deckJacCharacter_eigenchart (g e : DeckAut) (w : Fin 2 → ℂ)
    (hw : ∀ i, g (e (X i)) = C (w i) * e (X i)) :
    deckJacCharacter g = w 0 * w 1 := by
  have H := Problem.repair_minor_change (pderiv 0) (pderiv 1) g.toAlgHom
    (e (X 0)) (e (X 1))
  change Problem.repairMinor (g (e (X 0))) (g (e (X 1))) =
    g (Problem.repairMinor (e (X 0)) (e (X 1))) *
      Problem.repairMinor (g (X 0)) (g (X 1)) at H
  rw [hw 0, hw 1, deck_minor_scaled, (deckJacScalar_spec e).1, (deckJacScalar_spec g).1,
    show g (C (deckJacScalar e)) = C (deckJacScalar e) from g.commutes _] at H
  have h : (w 0 * w 1) * deckJacScalar e = deckJacScalar e * deckJacScalar g := by
    simpa only [map_mul, constantCoeff_C] using
      congrArg (constantCoeff (σ := Fin 2) (R := ℂ)) H
  exact (mul_left_cancel₀ (deckJacScalar_spec e).2 ((mul_comm _ _).trans h)).symm

theorem deck_eigenchart_det_kernel (g e : DeckAut) (w : Fin 2 → ℂ)
    (hw : ∀ i, g (e (X i)) = C (w i) * e (X i))
    (hmoved : ({i | w i ≠ 1} : Set (Fin 2)).Subsingleton)
    (h : deckJacCharacter g = 1) : g = 1 := by
  have hp := (deckJacCharacter_eigenchart g e w hw).symm.trans h
  have h0or : w 0 = 1 ∨ w 1 = 1 := by
    by_cases h0 : w 0 = 1
    · exact Or.inl h0
    · right
      by_contra h1
      exact (by decide : (0 : Fin 2) ≠ 1) (hmoved (a := 0) h0 (b := 1) h1)
  have h01 : w 0 = 1 ∧ w 1 = 1 := by
    rcases h0or with h0 | h1
    · exact ⟨h0, by simpa only [h0, one_mul] using hp⟩
    · exact ⟨by simpa only [h1, mul_one] using hp, h1⟩
  have hall (i : Fin 2) : w i = 1 := by
    fin_cases i
    · exact h01.1
    · exact h01.2
  have he : g.toAlgHom.comp e.toAlgHom = e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (e (X i)) = e (X i)
    rw [hw, hall, map_one, one_mul]
  apply DFunLike.ext
  intro p
  obtain ⟨v, rfl⟩ := e.surjective p
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 600000 in
theorem finite_deck_reflections_cyclic {G : Type*} [Group G] [Finite G]
    (ρ : G →* DeckAut) (hρ : Function.Injective ρ)
    (charts : ∀ a : G, ∃ (e : DeckAut) (w : Fin 2 → ℂ),
      (∀ i, ρ a (e (X i)) = C (w i) * e (X i)) ∧
      ({i | w i ≠ 1} : Set (Fin 2)).Subsingleton) :
    IsCyclic G := by
  let χ := deckJacCharacter.comp ρ
  have ker (a : G) (ha : χ a = 1) : a = 1 := by
    obtain ⟨e, w, hw, hm⟩ := charts a
    exact hρ ((deck_eigenchart_det_kernel (ρ a) e w hw hm ha).trans ρ.map_one.symm)
  have hinj : Function.Injective χ := by
    intro a b hab
    have hh : χ (a * b⁻¹) = 1 := by rw [map_mul, hab, ← map_mul]; simp
    simpa using ker _ hh
  first
  | exact isCyclic_of_injective_ringHom χ hinj
  | exact?
```
