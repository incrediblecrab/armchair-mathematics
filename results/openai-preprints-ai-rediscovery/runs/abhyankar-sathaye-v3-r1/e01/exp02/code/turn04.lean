import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

abbrev CalRing := MvPolynomial (Fin 3) ℂ

noncomputable def calW (m : ℕ) : CalRing :=
  MvPolynomial.X 2 + MvPolynomial.X 0 ^ m

noncomputable def calV (m : ℕ) : CalRing :=
  MvPolynomial.X 1 + calW m ^ m

noncomputable def calF (m : ℕ) : CalRing :=
  MvPolynomial.X 0 + calV m ^ m

noncomputable def calSlice (i : Fin 3) : CalRing →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun j => if j = i then X else 1)

theorem calSliceDegree (i : Fin 3) (p : CalRing) :
    (calSlice i p).natDegree ≤ MvPolynomial.degreeOf i p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [calSlice, MvPolynomial.aeval_monomial]
  have hp : d.prod (fun j k => (if j = i then (X : Polynomial ℂ) else 1) ^ k) =
      X ^ d i := by
    unfold Finsupp.prod
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      have hdi : d i = 0 := by
        simpa only [Finsupp.mem_support_iff, not_not] using hi
      simp [hdi]
  rw [hp]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow (R := ℂ) _).le.trans (MvPolynomial.le_degreeOf_of_mem_support i hd))

theorem calSectionDegrees (m : ℕ) (hm : 2 ≤ m) (x y z : Polynomial ℂ)
    (hs : x + (y + (z + x ^ m) ^ m) ^ m = X)
    (hx : x.natDegree < m) (hz : z.natDegree < m) :
    x.natDegree = 1 ∧ y.natDegree = m * m := by
  let w := z + x ^ m
  let v := y + w ^ m
  have he : x + v ^ m = X := hs
  have he' : v ^ m = X - x := by rw [← he]; ring
  have hsmall : (v ^ m).natDegree < m := by
    rw [he']
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt_iff.mpr
    exact ⟨by rw [natDegree_X]; omega, hx⟩
  have hv : v.natDegree = 0 := by
    by_contra hn
    have hpos : 1 ≤ v.natDegree := by omega
    have hle : m ≤ (v ^ m).natDegree := by
      simpa only [natDegree_pow, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using
        Nat.mul_le_mul_left m hpos
    omega
  have hvp : (v ^ m).natDegree = 0 := by simp [natDegree_pow, hv]
  have hx' : x = X - v ^ m := by rw [← he]; ring
  have hxone : x.natDegree = 1 := by
    have hlt : (v ^ m).natDegree < (X : Polynomial ℂ).natDegree := by
      rw [hvp, natDegree_X]; decide
    rw [hx', natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X]
  have hxp : (x ^ m).natDegree = m := by simp [natDegree_pow, hxone]
  have hw : w.natDegree = m := by
    have hlt : z.natDegree < (x ^ m).natDegree := by simpa only [hxp] using hz
    change (z + x ^ m).natDegree = m
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hxp]
  have hwp : (w ^ m).natDegree = m * m := by simp [natDegree_pow, hw]
  have hy : y = v - w ^ m := by dsimp [v]; ring
  have hmpos : 0 < m := by omega
  have hlt : v.natDegree < (w ^ m).natDegree := by
    rw [hv, hwp]
    exact Nat.mul_pos hmpos hmpos
  refine ⟨hxone, ?_⟩
  rw [hy, natDegree_sub_eq_right_of_natDegree_lt hlt, hwp]

theorem calEveryCompletionLower (m : ℕ) (hm : 2 ≤ m)
    (φ : CalRing ≃ₐ[ℂ] CalRing) (i : Fin 3) (hφ : φ (MvPolynomial.X i) = calF m) :
    ∃ j : Fin 3, m ≤ MvPolynomial.degreeOf i (φ.symm (MvPolynomial.X j)) := by
  by_contra! hn
  let f := (calSlice i).comp φ.symm.toAlgHom
  have he : f (calF m) = X := by
    change calSlice i (φ.symm (calF m)) = X
    rw [← hφ, φ.symm_apply_apply]
    simp [calSlice]
  simp only [calF, calV, calW, map_add, map_pow] at he
  have hdeg (j : Fin 3) : (f (MvPolynomial.X j)).natDegree < m :=
    lt_of_le_of_lt (calSliceDegree i _) (hn j)
  obtain ⟨_, hy⟩ := calSectionDegrees m hm _ _ _ he (hdeg 0) (hdeg 2)
  have hylt := hdeg 1
  rw [hy] at hylt
  have hm2 : m ≤ m * m := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  omega



end Problem
