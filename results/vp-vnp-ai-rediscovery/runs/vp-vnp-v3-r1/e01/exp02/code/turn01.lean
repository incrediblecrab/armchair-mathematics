import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


open scoped BigOperators

def hpHotAt {I : Type*} (b : I → Bool) (j : I) : Prop :=
  b j = true ∧ ∀ k, k ≠ j → b k = false

def hpBit (A : Type*) [Zero A] [One A] (b : Bool) : A :=
  if b then 1 else 0

section
variable {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]

def hpTerm (z : I → A) (j : I) : A :=
  z j * ∏ k ∈ Finset.univ.erase j, (1 - z k)

def hpHot (z : I → A) : A :=
  ∑ j, hpTerm z j

theorem hpTerm_hot {b : I → Bool} {j : I} (h : hpHotAt b j) :
    hpTerm (fun k => hpBit A (b k)) j = 1 := by
  have hp : (∏ k ∈ Finset.univ.erase j, (1 - hpBit A (b k))) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp [hpBit, h.2 k (Finset.mem_erase.mp hk).1]
  unfold hpTerm
  rw [hp]
  simp [hpBit, h.1]

theorem hpTerm_not_hot {b : I → Bool} {j : I} (h : ¬ hpHotAt b j) :
    hpTerm (fun k => hpBit A (b k)) j = 0 := by
  classical
  by_cases hj : b j = true
  · by_cases hs : ∀ k, k ≠ j → b k = false
    · exact (h ⟨hj, hs⟩).elim
    push_neg at hs
    obtain ⟨k, hkj, hk⟩ := hs
    have hkt : b k = true := by cases hb : b k <;> simp_all
    have hp : (∏ t ∈ Finset.univ.erase j, (1 - hpBit A (b t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        (by simp [hpBit, hkt])
    unfold hpTerm
    rw [hp, mul_zero]
  · simp [hpTerm, hpBit, hj]

theorem hpHot_hot {b : I → Bool} {j : I} (h : hpHotAt b j) :
    hpHot (fun k => hpBit A (b k)) = 1 := by
  unfold hpHot
  rw [Finset.sum_eq_single j]
  · exact hpTerm_hot h
  · intro k _ hkj
    apply hpTerm_not_hot
    intro hk
    simpa [hk.1] using h.2 k hkj
  · simp

theorem hpHot_no_hot {b : I → Bool} (h : ¬ ∃ j, hpHotAt b j) :
    hpHot (fun k => hpBit A (b k)) = 0 := by
  unfold hpHot
  apply Finset.sum_eq_zero
  intro j _
  exact hpTerm_not_hot (fun hj => h ⟨j, hj⟩)

theorem hpHot_eq_one_iff [Nontrivial A] (b : I → Bool) :
    hpHot (fun k => hpBit A (b k)) = 1 ↔ ∃ j, hpHotAt b j := by
  constructor
  · intro h
    by_contra hn
    exact zero_ne_one ((hpHot_no_hot (A := A) hn).symm.trans h)
  · rintro ⟨j, hj⟩
    exact hpHot_hot hj

theorem hpHot_map {B : Type*} [CommRing B] (φ : A →+* B) (z : I → A) :
    φ (hpHot z) = hpHot (fun k => φ (z k)) := by
  simp [hpHot, hpTerm, map_sum, map_prod]

end



end Problem
