```lean
namespace SixLND

variable {B : Type} [CommRing B] [Algebra ℂ B]

def jet (D : Derivation ℂ B B) (k : ℕ) : B →ₗ[ℂ] B := D.toLinearMap ^ k

theorem jet_step (D : Derivation ℂ B B) (k : ℕ) (p : B) :
    jet D (k+1) p = jet D k (D p) := by
  unfold jet
  rw [pow_succ]
  rfl

theorem jet_pad (D : Derivation ℂ B B) {k : ℕ} {p : B}
    (h : jet D k p = 0) (m : ℕ) : jet D (m+k) p = 0 := by
  change (D.toLinearMap ^ (m+k)) p = 0
  rw [pow_add]
  change jet D m (jet D k p) = 0
  rw [h, map_zero]

theorem jet_mul_zero (D : Derivation ℂ B B) (m n : ℕ) (p q : B)
    (hp : jet D m p = 0) (hq : jet D n q = 0) :
    jet D (m+n) (p*q) = 0 := by
  induction m generalizing n p q with
  | zero =>
    change p = 0 at hp
    simp [hp]
  | succ m ih =>
    induction n generalizing p q with
    | zero =>
      change q = 0 at hq
      simp [hq]
    | succ n jh =>
      have hp' : jet D m (D p) = 0 := (jet_step D m p).symm.trans hp
      have hq' : jet D n (D q) = 0 := (jet_step D n q).symm.trans hq
      have e₁ := ih (n+1) (D p) q hp' hq
      have e₂ := jh p (D q) hp hq'
      rw [show (m+1)+(n+1) = ((m+1)+n)+1 by omega, jet_step,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, e₂,
        mul_comm q (D p), show (m+1)+n = m+(n+1) by omega, e₁, add_zero]

def dies (D : Derivation ℂ B B) (p : B) : Prop := ∃ k, jet D k p = 0

theorem dies_pre (D : Derivation ℂ B B) {p : B} (h : dies D (D p)) : dies D p := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, (jet_step D k p).trans hk⟩

def nilAlg (D : Derivation ℂ B B) : Subalgebra ℂ B where
  carrier := dies D
  add_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨m+k, ?_⟩
    rw [map_add, jet_pad D hk m, Nat.add_comm m k, jet_pad D hm k, add_zero]
  mul_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k+m, jet_mul_zero D k m p q hk hm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨1, ?_⟩
    change (D.toLinearMap ^ 1) _ = 0
    rw [pow_one]
    exact D.map_algebraMap c

theorem nil_pre (D : Derivation ℂ B B) {p : B} (hp : D p ∈ nilAlg D) :
    p ∈ nilAlg D := dies_pre D hp

theorem nil_fixed (D : Derivation ℂ B B) {p : B} (hp : D p = 0) :
    p ∈ nilAlg D := nil_pre D (hp ▸ (nilAlg D).zero_mem)

open MvPolynomial

theorem nil_all {ι : Type} (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (hX : ∀ i, X i ∈ nilAlg D) (p : MvPolynomial ι ℂ) : dies D p := by
  change p ∈ nilAlg D
  induction p using MvPolynomial.induction_on with
  | C c => exact (nilAlg D).algebraMap_mem c
  | add p q hp hq => exact (nilAlg D).add_mem hp hq
  | mul_X p i hp => exact (nilAlg D).mul_mem hp (hX i)

#check MvPolynomial.mkDerivation_X
#check Derivation.map_algebraMap
#check Ideal.Quotient.liftₐ
#check MvPolynomial.aeval_X

end SixLND
```
