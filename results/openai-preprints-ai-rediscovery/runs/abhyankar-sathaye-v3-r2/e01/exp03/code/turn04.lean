import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


section
variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]

theorem divLift_eval_injective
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
      have hz : q.eval₂ σ F * F = 0 := by
        simpa [Polynomial.eval₂_mul] using he
      rw [ih ((mul_eq_zero.mp hz).resolve_right hn), zero_mul]
  intro p q he
  apply sub_eq_zero.mp
  apply ker
  change (Polynomial.eval₂RingHom σ F) (p - q) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

theorem divLift_terminates_iff_rep
    (π : A →+* B) (σ : B →+* A) (F : A) (δ : A → A)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0)
    (hδ : ∀ a, a = σ (π a) + F * δ a) (a : A) :
    (∃ k : ℕ, (δ^[k]) a = 0) ↔ ∃ p : Polynomial B, p.eval₂ σ F = a := by
  have drop (b : B) (r : A) : δ (σ b + F * r) = r := by
    have h := hδ (σ b + F * r)
    rw [map_add, map_mul, hσ, hF, zero_mul, add_zero] at h
    exact mul_left_cancel₀ hn (add_left_cancel h).symm
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing a with
    | zero =>
      have hz : a = 0 := by simpa using hk
      exact ⟨0, by simp [hz]⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (δ a) (by simpa only [Function.iterate_succ_apply] using hk)
      refine ⟨Polynomial.C (π a) + Polynomial.X * p, ?_⟩
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hp] using (hδ a).symm
  · rintro ⟨p, rfl⟩
    have aux : ∀ b : B, ∃ k : ℕ, (δ^[k]) (σ b + p.eval₂ σ F) = 0 := by
      refine Polynomial.recOnHorner
        (M := fun q => ∀ b : B, ∃ k : ℕ, (δ^[k]) (σ b + q.eval₂ σ F) = 0) p ?_ ?_ ?_
      · intro b
        exact ⟨1, by simpa using drop b 0⟩
      · intro q c _ _ ih b
        obtain ⟨k, hk⟩ := ih (b + c)
        exact ⟨k, by simpa [Polynomial.eval₂_add, add_assoc, add_comm, add_left_comm] using hk⟩
      · intro q _ ih b
        obtain ⟨k, hk⟩ := ih 0
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, Polynomial.eval₂_mul, Polynomial.eval₂_X,
          mul_comm _ F, drop]
        simpa using hk
    simpa using aux 0

end

noncomputable def divLift_evalAlgHom {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (σ : B →ₐ[K] A) (F : A) :
    Polynomial B →ₐ[K] A :=
  { Polynomial.eval₂RingHom σ.toRingHom F with
    commutes' := fun r => by
      change Polynomial.eval₂ σ.toRingHom F (Polynomial.C (algebraMap K B r)) = _
      simp }

theorem divLift_coordinate_of_termination (n : ℕ) (F : MvPolynomial (Fin (n+1)) ℂ)
    (π : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (σ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (δ : MvPolynomial (Fin (n+1)) ℂ → MvPolynomial (Fin (n+1)) ℂ)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0)
    (hδ : ∀ a, a = σ (π a) + F * δ a)
    (ht : ∀ i : Fin (n+1), ∃ k : ℕ, (δ^[k]) (MvPolynomial.X i) = 0) :
    IsCoordinate (n+1) F := by
  let f := divLift_evalAlgHom σ F
  have hx (i : Fin (n+1)) : ∃ q, f q = MvPolynomial.X i :=
    (divLift_terminates_iff_rep π.toRingHom σ.toRingHom F δ hσ hF hn hδ _).mp (ht i)
  have hs : Function.Surjective f := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap ℂ _ r, f.commutes r⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
    | mul_X a i ha =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hx i
      exact ⟨p * q, by rw [map_mul, hp, hq]⟩
  let e := AlgEquiv.ofBijective f
    ⟨divLift_eval_injective π.toRingHom σ.toRingHom F hσ hF hn, hs⟩
  refine ⟨(MvPolynomial.finSuccEquiv ℂ n).trans e, 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  change Polynomial.eval₂ σ.toRingHom F Polynomial.X = F
  simp



end Problem
