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


noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem one_witness_square_sum {V : Type} :
    (∑ e : Fin 1 → Bool, plugBits (V := V) e (X (.inr 0) ^ 2)) = 1 := by
  classical
  calc
    _ = plugBits (V := V) (fun _ : Fin 1 => true) (X (.inr 0) ^ 2) := by
      apply Finset.sum_eq_single
      · intro e _ he
        have h : e 0 = false := by
          cases hb : e 0 with
          | false => rfl
          | true =>
            exfalso
            apply he
            funext i
            simpa only [Subsingleton.elim i (0 : Fin 1)] using hb
        simp [plugBits, h]
      · simp
    _ = 1 := by simp [plugBits]

noncomputable def bitLiteral {V : Type} {r : ℕ} (i : Fin r) (b : Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) :=
  if b then X (.inr i) else 1 - X (.inr i)

theorem plugBits_bitLiteral {V : Type} {r : ℕ} (e : Fin r → Bool) (i : Fin r) (b : Bool) :
    plugBits (V := V) e (bitLiteral i b) = if e i = b then 1 else 0 := by
  cases b <;> cases h : e i <;> simp [bitLiteral, plugBits, h]

noncomputable def bitPoint {V : Type} {r : ℕ} (v : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) :=
  ∏ i, bitLiteral i (v i)

theorem plugBits_bitPoint {V : Type} {r : ℕ} (e v : Fin r → Bool) :
    plugBits (V := V) e (bitPoint v) = if e = v then 1 else 0 := by
  classical
  by_cases h : e = v
  · subst v
    simp [bitPoint, plugBits_bitLiteral]
  · have hex : ∃ i, e i ≠ v i := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [if_neg h]
    simp only [bitPoint, map_prod, plugBits_bitLiteral]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sum_plugBits_mul_bitPoint {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (v : Fin r → Bool) :
    (∑ e : Fin r → Bool, plugBits e (p * bitPoint v)) = plugBits v p := by
  classical
  simp [map_mul, plugBits_bitPoint, mul_ite]

noncomputable def bitTablePoly {V : Type} {r : ℕ} (t : (Fin r → Bool) → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) :=
  ∑ v, if t v then bitPoint v else 0

theorem plugBits_bitTablePoly {V : Type} {r : ℕ} (t : (Fin r → Bool) → Bool)
    (e : Fin r → Bool) :
    plugBits (V := V) e (bitTablePoly t) = if t e then 1 else 0 := by
  classical
  unfold bitTablePoly
  rw [map_sum]
  calc
    _ = plugBits (V := V) e (if t e then bitPoint e else 0) := by
      apply Finset.sum_eq_single e
      · intro v _ hv
        cases ht : t v <;> simp [ht, plugBits_bitPoint, Ne.symm hv]
      · simp
    _ = _ := by cases ht : t e <;> simp [ht, plugBits_bitPoint]

theorem card_summary_of_reads_products {V A : Type} [Fintype A] {r : ℕ}
    (state : MvPolynomial (V ⊕ Fin r) (ZMod 2) → A)
    (readPair : A → A → MvPolynomial V (ZMod 2))
    (ok : ∀ p q, readPair (state p) (state q) = ∑ e : Fin r → Bool, plugBits e (p * q)) :
    2 ^ (2 ^ r) ≤ Fintype.card A := by
  classical
  let encode (t : (Fin r → Bool) → Bool) := state (bitTablePoly t)
  have hinj : Function.Injective encode := by
    intro t u heq
    funext v
    have hh := congrArg (fun s => readPair s (state (bitPoint v))) heq
    change readPair (state (bitTablePoly t)) (state (bitPoint v)) =
      readPair (state (bitTablePoly u)) (state (bitPoint v)) at hh
    simp only [ok, sum_plugBits_mul_bitPoint, plugBits_bitTablePoly] at hh
    cases ht : t v <;> cases hu : u v <;> simp_all
  simpa using Fintype.card_le_of_injective encode hinj



end Problem
