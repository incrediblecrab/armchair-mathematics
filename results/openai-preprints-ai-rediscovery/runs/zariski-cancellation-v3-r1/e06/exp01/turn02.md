```lean
namespace TranslationDescent
open Polynomial

variable {A : Type} [CommRing A] [Algebra ℂ A]

def Bound (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Prop :=
  (∀ a : A, (D (C a)).natDegree ≤ d) ∧ (D X).natDegree ≤ d + 1

theorem exists_bound [Algebra.FiniteType ℂ A] (D : Derivation ℂ A[X] A[X]) :
    ∃ d, Bound D d := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let d := max (s.sup fun a => (D (C a)).natDegree) (D X).natDegree
  refine ⟨d, ?_, (le_max_right _ _).trans (Nat.le_succ d)⟩
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact (Finset.le_sup (f := fun a => (D (C a)).natDegree) hx).trans (le_max_left _ _)
  | algebraMap c =>
    change (D (algebraMap ℂ A[X] c)).natDegree ≤ d
    simp
  | add x y _ _ hx hy =>
    simpa only [map_add] using (natDegree_add_le (D (C x)) (D (C y))).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simpa using hy)
    · exact natDegree_mul_le.trans (by simpa using hx)

def base (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Derivation ℂ A A :=
  Derivation.mk'
    { toFun := fun a => (D (C a)).coeff d
      map_add' := by intro a b; simp
      map_smul' := by
        intro c a
        change (D (Polynomial.CAlgHom (R := ℂ) (c • a))).coeff d = _
        rw [map_smul, map_smul, coeff_smul]
        rfl }
    (by intro a b; simp [Derivation.leibniz, smul_eq_mul])

theorem base_apply (D : Derivation ℂ A[X] A[X]) (d : ℕ) (a : A) :
    base D d a = (D (C a)).coeff d := rfl

theorem top_monomial (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (a : A) (k : ℕ) :
    (D (C a * X ^ k)).natDegree ≤ k + d ∧
    (D (C a * X ^ k)).coeff (k+d) = base D d a + (k:A) * a * (D X).coeff (d+1) := by
  induction k with
  | zero => simpa [base_apply] using h.1 a
  | succ k ih =>
    let m : A[X] := C a * X^k
    have hm : m.natDegree ≤ k :=
      natDegree_mul_le.trans (by simp)
    have hmc : m.coeff k = a := by simp [m]
    have he : D (C a * X^(k+1)) = X * D m + m * D X := by
      rw [pow_succ, ← mul_assoc, Derivation.leibniz]
      simp only [m, smul_eq_mul, add_comm]
    have hx : (X : A[X]).natDegree ≤ 1 := natDegree_X_le
    change (D m).natDegree ≤ k+d ∧ _ at ih
    rw [he]
    constructor
    · apply (natDegree_add_le _ _).trans
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by have := h.2; omega))
    · have h₁ := coeff_mul_add_eq_of_natDegree_le hx ih.1
      have h₂ := coeff_mul_add_eq_of_natDegree_le hm h.2
      rw [coeff_add, show k+1+d = 1+(k+d) by omega, h₁,
        show 1+(k+d) = k+(d+1) by omega, h₂, hmc, coeff_X_one, one_mul]
      change (D m).coeff (k+d) = _ at ih ⊢ <;> first | assumption | skip

theorem top_step (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) :
    (D p).natDegree ≤ k+d ∧ (D p).coeff (k+d) =
      base D d (p.coeff k) + (k:A) * p.coeff k * (D X).coeff (d+1) := by
  induction p using induction_with_natDegree_le _ k with
  | zero => simp
  | C_mul_pow j a ha hj =>
    obtain ⟨hb, hc⟩ := top_monomial D h a j
    rcases hj.eq_or_lt with rfl | hj
    · simpa using And.intro hb hc
    · have hm : (C a * X^j).natDegree ≤ j := natDegree_mul_le.trans (by simp)
      rw [coeff_eq_zero_of_natDegree_lt (p := C a * X^j) (hm.trans_lt hj),
        coeff_eq_zero_of_natDegree_lt (p := D (C a * X^j)) (by omega)]
      simp [show (D (C a * X^j)).natDegree ≤ k+d by omega]
  | add f g hfg hg hf hg' =>
    obtain ⟨bf, cf⟩ := hf
    obtain ⟨bg, cg⟩ := hg'
    simp only [map_add, coeff_add, cf, cg]
    exact ⟨(natDegree_add_le _ _).trans (max_le bf bg), by ring⟩
  | df => exact hp

end TranslationDescent
```
