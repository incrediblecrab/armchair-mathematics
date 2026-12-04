```lean
namespace TranslationDescent
open Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A]

def Bound (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Prop :=
  (∀ a : A, (D (Polynomial.C a)).natDegree ≤ d) ∧ (D Polynomial.X).natDegree ≤ d + 1

theorem scalar_zero (D : Derivation ℂ A[X] A[X]) (c : ℂ) :
    D (Polynomial.C (algebraMap ℂ A c)) = 0 := by
  change D (algebraMap ℂ A[X] c) = 0
  exact?

theorem exists_bound [Algebra.FiniteType ℂ A] (D : Derivation ℂ A[X] A[X]) :
    ∃ d, Bound D d := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let d := max (s.sup fun a => (D (Polynomial.C a)).natDegree) (D Polynomial.X).natDegree
  refine ⟨d, ?_, (le_max_right _ _).trans (Nat.le_succ d)⟩
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact (Finset.le_sup (f := fun a => (D (Polynomial.C a)).natDegree) hx).trans (le_max_left _ _)
  | algebraMap c => simp [scalar_zero]
  | add x y _ _ hx hy =>
    simpa only [map_add] using (natDegree_add_le (D (Polynomial.C x)) (D (Polynomial.C y))).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simpa using hy))
      (natDegree_mul_le.trans (by simpa using hx)))

noncomputable def base (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Derivation ℂ A A :=
  Derivation.mk'
    { toFun := fun a => (D (Polynomial.C a)).coeff d
      map_add' := by intro a b; simp
      map_smul' := by
        intro c a
        change (D (Polynomial.C (c • a))).coeff d = c • (D (Polynomial.C a)).coeff d
        simp only [Algebra.smul_def, map_mul]
        simp only [Derivation.leibniz, smul_eq_mul, scalar_zero, mul_zero, add_zero, coeff_C_mul] }
    (by intro a b; simp [Derivation.leibniz, smul_eq_mul])

theorem base_apply (D : Derivation ℂ A[X] A[X]) (d : ℕ) (a : A) :
    base D d a = (D (Polynomial.C a)).coeff d := rfl

variable [IsDomain A]

theorem top_monomial (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (a : A) (k : ℕ) :
    (D (Polynomial.C a * Polynomial.X ^ k)).natDegree ≤ k + d ∧
    (D (Polynomial.C a * Polynomial.X ^ k)).coeff (k+d) =
      base D d a + (k:A) * a * (D Polynomial.X).coeff (d+1) := by
  induction k with
  | zero => simpa [base_apply] using h.1 a
  | succ k ih =>
    let m : A[X] := Polynomial.C a * Polynomial.X^k
    have hm : m.natDegree ≤ k := natDegree_mul_le.trans (by simp)
    have hmc : m.coeff k = a := by simp [m]
    have he : D (Polynomial.C a * Polynomial.X^(k+1)) = Polynomial.X * D m + m * D Polynomial.X := by
      rw [pow_succ, ← mul_assoc, Derivation.leibniz]
      exact add_comm _ _
    have hx : (Polynomial.X : A[X]).natDegree ≤ 1 := natDegree_X_le
    obtain ⟨hb, hc⟩ := ih
    change (D m).natDegree ≤ k+d at hb
    change (D m).coeff (k+d) = _ at hc
    have hw := h.2
    rw [he]
    constructor
    · exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    · have h₁ := coeff_mul_add_eq_of_natDegree_le hx hb
      have h₂ := coeff_mul_add_eq_of_natDegree_le hm hw
      rw [coeff_add, show k+1+d = 1+(k+d) by omega, h₁,
        show 1+(k+d) = k+(d+1) by omega, h₂, hmc, coeff_X_one, one_mul, hc, Nat.cast_succ]
      ring

theorem top_step (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) :
    (D p).natDegree ≤ k+d ∧ (D p).coeff (k+d) =
      base D d (p.coeff k) + (k:A) * p.coeff k * (D Polynomial.X).coeff (d+1) := by
  refine induction_with_natDegree_le (fun q => (D q).natDegree ≤ k+d ∧
    (D q).coeff (k+d) = base D d (q.coeff k) + (k:A) * q.coeff k * (D Polynomial.X).coeff (d+1))
    k ?_ ?_ ?_ p hp
  · simp
  · intro j a ha hj
    obtain ⟨hb, hc⟩ := top_monomial D h a j
    rcases hj.eq_or_lt with rfl | hj
    · simpa using And.intro hb hc
    · have hm : (Polynomial.C a * Polynomial.X^j).natDegree ≤ j := natDegree_mul_le.trans (by simp)
      rw [coeff_eq_zero_of_natDegree_lt (p := Polynomial.C a * Polynomial.X^j) (hm.trans_lt hj),
        coeff_eq_zero_of_natDegree_lt (p := D (Polynomial.C a * Polynomial.X^j)) (by omega)]
      simp [show (D (Polynomial.C a * Polynomial.X^j)).natDegree ≤ k+d by omega]
  · intro f g _ _ hf hg
    obtain ⟨bf, cf⟩ := hf
    obtain ⟨bg, cg⟩ := hg
    simp only [map_add, coeff_add, cf, cg, map_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le bf bg), by ring⟩

def step (E : Derivation ℂ A A) (b : A) (k : ℕ) (a : A) : A := E a + (k:A)*a*b

def jet (E : Derivation ℂ A A) (b : A) (d k : ℕ) (a : A) : ℕ → A
  | 0 => a
  | r+1 => step E b (k+r*d) (jet E b d k a r)

theorem jet_coeff (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) (r : ℕ) :
    (D^[r] p).natDegree ≤ k+r*d ∧ (D^[r] p).coeff (k+r*d) =
      jet (base D d) ((D Polynomial.X).coeff (d+1)) d k (p.coeff k) r := by
  induction r with
  | zero => simpa [jet] using hp
  | succ r ih =>
    have H := top_step D h (k+r*d) (D^[r] p) ih.1
    rw [ih.2] at H
    simpa only [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc, jet, step] using H

theorem jet_nil (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (hn : ∀ p : A[X], ∃ r : ℕ, D^[r] p = 0) (k : ℕ) (a : A) :
    ∃ r, jet (base D d) ((D Polynomial.X).coeff (d+1)) d k a r = 0 := by
  let p := Polynomial.C a * Polynomial.X ^ k
  obtain ⟨r, hr⟩ := hn p
  have H := (jet_coeff D h k p (natDegree_mul_le.trans (by simp)) r).2.symm
  rw [hr] at H
  exact ⟨r, by simpa [p] using H⟩

#check Nat.find_min
#check Nat.find_min'
#check Nat.cast_ofNat
#check Nat.choose_succ_succ
#check Function.iterate_add_apply
#check Function.iterate_zero_apply

end TranslationDescent
```
