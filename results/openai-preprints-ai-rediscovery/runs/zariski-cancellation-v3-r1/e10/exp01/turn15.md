```lean
namespace SplitPlane

open MvPolynomial

abbrev R := MvPolynomial (Fin 2) ℂ
abbrev Param := R →ₐ[ℂ] Polynomial ℂ

private noncomputable def slideHom (i j : Fin 2) (c : ℂ) (k : ℕ) : R →ₐ[ℂ] R :=
  aeval fun t => if t = i then X t + C c * X j ^ k else X t

private theorem slideHom_X (i j t : Fin 2) (c : ℂ) (k : ℕ) :
    slideHom i j c k (X t) = if t = i then X t + C c * X j ^ k else X t :=
  aeval_X _ _

private theorem slideInv (i j : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) :
    (slideHom i j c k).comp (slideHom i j (-c) k) = AlgHom.id ℂ R := by
  apply MvPolynomial.algHom_ext
  intro t
  change slideHom i j c k (slideHom i j (-c) k (X t)) = X t
  by_cases ht : t = i
  · subst t
    simp [slideHom_X, hij.symm]
  · simp [slideHom_X, ht]

noncomputable def slide (i j : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) : R ≃ₐ[ℂ] R :=
  AlgEquiv.ofAlgHom (slideHom i j c k) (slideHom i j (-c) k)
    (slideInv i j hij c k) (by simpa only [neg_neg] using slideInv i j hij (-c) k)

theorem slide_X (i j t : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) :
    slide i j hij c k (X t) = if t = i then X t + C c * X j ^ k else X t :=
  slideHom_X _ _ _ _ _

open Polynomial in
theorem lower_degree {p q : Polynomial ℂ} (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hd : q.natDegree ∣ p.natDegree) :
    ∃ (c : ℂ) (k : ℕ), (p + Polynomial.C c * q ^ k).natDegree < p.natDegree := by
  obtain ⟨k, hk⟩ := hd
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let c := p.leadingCoeff / q.leadingCoeff ^ k
  have hq' := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ hq')
  have hdeg : (Polynomial.C c * q ^ k).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_pow, hk, Nat.mul_comm]
  have hlc : (Polynomial.C c * q ^ k).leadingCoeff = p.leadingCoeff := by
    simp [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, c, hq']
  refine ⟨-c, k, ?_⟩
  rw [map_neg, neg_mul, ← sub_eq_add_neg]
  by_cases hz : p - Polynomial.C c * q ^ k = 0
  · simpa only [hz, Polynomial.natDegree_zero] using hp
  have hn : Polynomial.C c * q ^ k ≠ 0 := mul_ne_zero (by simpa using hc) (pow_ne_zero _ hq0)
  have heq : p.degree = (Polynomial.C c * q ^ k).degree := by
    rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hn, hdeg]
  have h := Polynomial.degree_sub_lt heq hp0 hlc.symm
  rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_eq_natDegree hp0] at h
  exact_mod_cast h

def degAt (π : Param) (i : Fin 2) : ℕ := (π (X i)).natDegree
def weight (π : Param) := degAt π 0 + degAt π 1

-- The non-elementary degree-divisibility assertion is not assumed to be proved.
def DegreeDivisibility : Prop :=
  ∀ π : Param, Function.Surjective π → 0 < degAt π 0 → 0 < degAt π 1 →
    degAt π 0 ∣ degAt π 1 ∨ degAt π 1 ∣ degAt π 0

private theorem reduceAt (π : Param) (i j : Fin 2) (hij : i ≠ j)
    (hi : 0 < degAt π i) (hj : 0 < degAt π j) (hd : degAt π j ∣ degAt π i) :
    ∃ T : R ≃ₐ[ℂ] R, degAt (π.comp T.toAlgHom) i < degAt π i ∧
      degAt (π.comp T.toAlgHom) j = degAt π j := by
  obtain ⟨c, k, h⟩ := lower_degree hi hj hd
  refine ⟨slide i j hij c k, ?_, ?_⟩
  · change (π (slide i j hij c k (X i))).natDegree < _
    have hc : π (C c) = Polynomial.C c := π.commutes c
    simpa only [slide_X, if_pos rfl, map_add, map_mul, map_pow, hc] using h
  · change (π (slide i j hij c k (X j))).natDegree = _
    rw [slide_X, if_neg hij.symm]
    rfl

theorem straighten_param_of_divisibility (D : DegreeDivisibility) (π : Param)
    (hπ : Function.Surjective π) :
    ∃ (T : R ≃ₐ[ℂ] R) (i : Fin 2), degAt (π.comp T.toAlgHom) i = 0 := by
  by_cases h₀ : degAt π 0 = 0
  · exact ⟨AlgEquiv.refl, 0, h₀⟩
  by_cases h₁ : degAt π 1 = 0
  · exact ⟨AlgEquiv.refl, 1, h₁⟩
  have pos₀ := Nat.pos_of_ne_zero h₀
  have pos₁ := Nat.pos_of_ne_zero h₁
  obtain ⟨U, hU⟩ : ∃ U : R ≃ₐ[ℂ] R, weight (π.comp U.toAlgHom) < weight π := by
    rcases D π hπ pos₀ pos₁ with hd | hd
    · obtain ⟨U, hl, he⟩ := reduceAt π 1 0 (by decide) pos₁ pos₀ hd
      exact ⟨U, by unfold weight; omega⟩
    · obtain ⟨U, hl, he⟩ := reduceAt π 0 1 (by decide) pos₀ pos₁ hd
      exact ⟨U, by unfold weight; omega⟩
  obtain ⟨T, i, hi⟩ := straighten_param_of_divisibility D (π.comp U.toAlgHom)
    (hπ.comp U.surjective)
  exact ⟨T.trans U, i, hi⟩
termination_by weight π

end SplitPlane
```
