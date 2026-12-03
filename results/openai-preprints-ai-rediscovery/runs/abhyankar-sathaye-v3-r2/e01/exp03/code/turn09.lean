import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


private theorem divLift_depth_sub_left {B : Type*} [CommRing B] [IsDomain B]
    (a b : Polynomial B) (h : b.natDegree < a.natDegree) :
    (a - b).natDegree = a.natDegree := by
  rw [sub_eq_add_neg]
  apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
  simpa using h

private theorem divLift_depth_sub_right {B : Type*} [CommRing B] [IsDomain B]
    (a b : Polynomial B) (h : a.natDegree < b.natDegree) :
    (a - b).natDegree = b.natDegree := by
  rw [sub_eq_add_neg, add_comm]
  have h' : a.natDegree < (-b).natDegree := by simpa using h
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h', Polynomial.natDegree_neg]

private theorem divLift_depth_degree {B : Type*} [CommRing B] [IsDomain B]
    (d : ℕ) (hd : 1 ≤ d) (x y : Polynomial B)
    (h : x + (y + x ^ d) ^ 2 = Polynomial.X) :
    d ≤ y.natDegree := by
  let w := y + x ^ d
  have hx : x = Polynomial.X - w ^ 2 := eq_sub_of_add_eq h
  have hy : y = w - x ^ d := by dsimp [w]; ring
  have hp (a : Polynomial B) (k : ℕ) : (a ^ k).natDegree = k * a.natDegree := by
    simp [Polynomial.natDegree_pow]
  have hwx : w.natDegree < x.natDegree := by
    by_cases hw : w.natDegree = 0
    · have hlt : (w ^ 2).natDegree < (Polynomial.X : Polynomial B).natDegree := by
        rw [hp, hw, Polynomial.natDegree_X]; decide
      rw [hx, divLift_depth_sub_left _ _ hlt, Polynomial.natDegree_X, hw]
      decide
    · have hlt : (Polynomial.X : Polynomial B).natDegree < (w ^ 2).natDegree := by
        rw [Polynomial.natDegree_X, hp]; omega
      rw [hx, divLift_depth_sub_right _ _ hlt, hp]
      omega
  have hmul : x.natDegree ≤ d * x.natDegree := by
    simpa using Nat.mul_le_mul_right x.natDegree hd
  have hlt : w.natDegree < (x ^ d).natDegree := by
    rw [hp]
    exact lt_of_lt_of_le hwx hmul
  have hdeg : y.natDegree = d * x.natDegree := by
    calc
      y.natDegree = (w - x ^ d).natDegree := congrArg _ hy
      _ = (x ^ d).natDegree := divLift_depth_sub_right _ _ hlt
      _ = d * x.natDegree := hp _ _
  rw [hdeg]
  have hpos : 1 ≤ x.natDegree := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hpos

private theorem divLift_depth_inj {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (π : A →+* B) (σ : B →+* A) (F : A)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0) :
    Function.Injective (Polynomial.eval₂ σ F) := by
  have residue (p : Polynomial B) : π (p.eval₂ σ F) = p.coeff 0 := by
    refine Polynomial.recOnHorner
      (M := fun q => π (q.eval₂ σ F) = q.coeff 0) p ?_ ?_ ?_
    · simp
    · intro q b _ _ ih
      simp [Polynomial.eval₂_add, Polynomial.coeff_add, ih, hσ]
    · intro q _ _
      simp [Polynomial.eval₂_mul, hF]
  have ker (p : Polynomial B) : p.eval₂ σ F = 0 → p = 0 := by
    refine Polynomial.recOnHorner
      (M := fun q => q.eval₂ σ F = 0 → q = 0) p ?_ ?_ ?_
    · exact fun _ => rfl
    · intro q b hq hb _ he
      have hh := residue (q + Polynomial.C b)
      rw [he, map_zero] at hh
      exact (hb (by simpa [Polynomial.coeff_add, hq] using hh.symm)).elim
    · intro q _ ih he
      have hz : q.eval₂ σ F * F = 0 := by simpa [Polynomial.eval₂_mul] using he
      rw [ih ((mul_eq_zero.mp hz).resolve_right hn), zero_mul]
  intro p q he
  apply sub_eq_zero.mp
  apply ker
  change (Polynomial.eval₂RingHom σ F) (p - q) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

theorem divLift_depth_bound {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (π : A →+* B) (σ : B →+* A)
    (F x y : A) (δ : A → A) (d m k : ℕ) (hd : 1 ≤ d)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0)
    (hδ : ∀ a, a = σ (π a) + F * δ a)
    (hxy : x + (y + x ^ d) ^ 2 = F)
    (hx : (δ^[m + 1]) x = 0) (hy : (δ^[k + 1]) y = 0) :
    d ≤ k := by
  have rep (j : ℕ) (a : A) (ha : (δ^[j + 1]) a = 0) :
      ∃ p : Polynomial B, p.eval₂ σ F = a ∧ p.natDegree ≤ j := by
    induction j generalizing a with
    | zero =>
      have hz : δ a = 0 := by simpa using ha
      refine ⟨Polynomial.C (π a), ?_, by simp⟩
      simpa [hz] using (hδ a).symm
    | succ j ih =>
      have hnext : (δ^[j + 1]) (δ a) = 0 := by
        simpa only [Function.iterate_succ_apply] using ha
      obtain ⟨p, hp, hpdeg⟩ := ih (δ a) hnext
      refine ⟨Polynomial.C (π a) + Polynomial.X * p, ?_, ?_⟩
      · simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hp] using (hδ a).symm
      · calc
          _ ≤ max (Polynomial.C (π a)).natDegree (Polynomial.X * p).natDegree := by
            apply Polynomial.natDegree_add_le
          _ ≤ j + 1 := by
            apply max_le
            · simp
            · calc
                _ ≤ (Polynomial.X : Polynomial B).natDegree + p.natDegree := by
                  apply Polynomial.natDegree_mul_le
                _ ≤ _ := by rw [Polynomial.natDegree_X]; omega
  obtain ⟨p, hp, _⟩ := rep m x hx
  obtain ⟨q, hq, hdeg⟩ := rep k y hy
  let ev := Polynomial.eval₂RingHom σ F
  have ep : ev p = x := hp
  have eqy : ev q = y := hq
  have eX : ev Polynomial.X = F := by
    change Polynomial.eval₂ σ F Polynomial.X = F
    simp
  have hpoly : p + (q + p ^ d) ^ 2 = Polynomial.X := by
    apply divLift_depth_inj π σ F hσ hF hn
    change ev (p + (q + p ^ d) ^ 2) = ev Polynomial.X
    simpa only [map_add, map_pow, ep, eqy, eX] using hxy
  exact (divLift_depth_degree d hd p q hpoly).trans hdeg



end Problem
