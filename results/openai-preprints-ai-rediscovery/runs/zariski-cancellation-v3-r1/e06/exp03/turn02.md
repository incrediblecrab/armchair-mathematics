```lean
open MvPolynomial

namespace Multisection

abbrev S (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def squareAt {n : ℕ} (i : Fin n) : S n →ₐ[ℂ] S n :=
  aeval fun j => if j = i then X j ^ 2 else X j

theorem squareAt_X {n : ℕ} (i j : Fin n) :
    squareAt i (X j) = if j = i then X j ^ 2 else X j := aeval_X _ _

theorem squareAt_injective {n : ℕ} (i : Fin n) : Function.Injective (squareAt i) := by
  classical
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  have hex : ∃ z : ℂ, z ^ 2 = x i := by
    first | exact IsAlgClosed.exists_pow_nat_eq (by decide : 2 ≠ 0) (x i)
          | exact IsAlgClosed.exists_pow_nat_eq (x i) (by decide : 2 ≠ 0)
          | exact?
  obtain ⟨z, hz⟩ := hex
  let y := Function.update x i z
  have he : (aeval y).comp (squareAt i) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i
    · subst j
      simp [squareAt_X, y, hz]
    · simp [squareAt_X, y, h]
  exact (DFunLike.congr_fun he p).symm.trans
    ((congrArg (aeval y) hpq).trans (DFunLike.congr_fun he q))

theorem squareAt_normal {n : ℕ} (i : Fin n) (p : S n) :
    ∃ a b : S n, p = squareAt i a + squareAt i b * X i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, by simp [show squareAt i (C c) = C c from (squareAt i).commutes c]⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, b, rfl⟩ := hp
    by_cases h : j = i
    · subst j
      exact ⟨b * X i, a, by simp only [map_mul, squareAt_X, if_pos rfl]; ring⟩
    · exact ⟨a * X j, b * X j, by simp only [map_mul, squareAt_X, if_neg h]; ring⟩

theorem fixed_iff_square {n : ℕ} (i : Fin n) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j = i then -X j else X j) (p : S n) :
    s p = p ↔ p ∈ (squareAt i).range := by
  have he : s.comp (squareAt i) = squareAt i := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [AlgHom.comp_apply, squareAt_X, h, hs]
  have hfix (a : S n) : s (squareAt i a) = squareAt i a := DFunLike.congr_fun he a
  constructor
  · intro h
    obtain ⟨a, b, hp⟩ := squareAt_normal i p
    rw [hp, map_add, map_mul, hfix, hfix, hs, if_pos rfl] at h
    have hh := add_left_cancel h
    have hz : (2 : S n) * (squareAt i b * X i) = 0 := by linear_combination -hh
    have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    exact ⟨a, by rw [hp, hz', add_zero]⟩
  · rintro ⟨a, rfl⟩
    exact hfix a

theorem unique_negative {n : ℕ} (N : Finset (Fin n)) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j)
    (t : S n) (ht : s t = -t) (hd : ∀ j ∈ N, t ∣ X j) :
    ∀ i ∈ N, ∀ j ∈ N, j = i := by
  have he : (aeval (0 : Fin n → ℂ)).comp s = aeval (0 : Fin n → ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j ∈ N <;> simp [AlgHom.comp_apply, hs, h]
  have h0 := DFunLike.congr_fun he t
  change aeval (0 : Fin n → ℂ) (s t) = aeval (0 : Fin n → ℂ) t at h0
  rw [ht, map_neg] at h0
  have ht0 : aeval (0 : Fin n → ℂ) t = 0 := by linear_combination -h0 / 2
  let L := fun (k : Fin n) (p : S n) => aeval (0 : Fin n → ℂ) (pderiv k p)
  have hL (k : Fin n) (p : S n) :
      L k (t * p) = (aeval (0 : Fin n → ℂ) p) * L k t := by
    simp [L, Derivation.leibniz, smul_eq_mul, ht0, mul_comm]
  have hX (k l : Fin n) : L k (X l) = if l = k then 1 else 0 := by
    by_cases h : l = k <;> simp [L, pderiv_X, Pi.single_apply, h, Ne.symm]
  intro i hi j hj
  by_contra hji
  obtain ⟨b, hb⟩ := hd i hi
  obtain ⟨c, hc⟩ := hd j hj
  have h₁ := congrArg (L i) hb
  have h₂ := congrArg (L j) hb
  have h₃ := congrArg (L j) hc
  rw [hX, if_pos rfl, hL] at h₁ h₃
  rw [hX, if_neg (Ne.symm hji), hL] at h₂
  rcases mul_eq_zero.mp h₂.symm with hb0 | htj
  · simp [hb0] at h₁
  · simp [htj] at h₃

#check IsAlgClosed.exists_pow_nat_eq
#check isNoetherian_iff_wellFounded
#check monotone_stabilizes
#check WellFounded.has_min
#check AlgEquiv.ofInjective
#check AlgEquiv.ofBijective
#check AlgEquiv.ofSubalgebras
#check Subalgebra.equivOfEq
#check QuadraticAlgebra.C
#check QuadraticAlgebra.re_mk
#check QuadraticAlgebra.im_mk
#check QuadraticAlgebra.re_mul
#check QuadraticAlgebra.im_mul
#check QuadraticAlgebra.C_mul_omega
#check QuadraticAlgebra.algebraMap_eq
#check AlgEquiv.ofAlgHom
end Multisection
```
