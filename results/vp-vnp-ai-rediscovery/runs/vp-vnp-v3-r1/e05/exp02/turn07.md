```lean
namespace DiagonalCondition

variable {A I J K : Type} [CommRing A] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def wt (t : A) (b : Bool) : A := if b then t else 1 - t

noncomputable def expect (t : A) (f : (I → Bool) → A) : A :=
  ∑ e : I → Bool, (∏ i, wt t (e i)) * f e

theorem expect_finset_sum {L : Type} (t : A) (s : Finset L) (f : L → (I → Bool) → A) :
    expect t (fun e => ∑ j ∈ s, f j e) = ∑ j ∈ s, expect t (f j) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_const_mul (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => c * f e) = c * expect t f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change (∏ i, wt t (e i)) * (c * f e) = c * ((∏ i, wt t (e i)) * f e)
  ac_rfl

theorem expect_mul_const (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => f e * c) = expect t f * c := by
  simpa only [mul_comm c] using expect_const_mul t c f

theorem expect_split (t : A) (f : ((I ⊕ J) → Bool) → A) :
    expect t f = expect t (fun a : I → Bool =>
      expect t (fun b : J → Bool => f (Sum.elim a b))) := by
  let E : ((I → Bool) × (J → Bool)) ≃ (I ⊕ J → Bool) :=
    { toFun := fun ab => Sum.elim ab.1 ab.2
      invFun := fun e => (fun i => e (.inl i), fun j => e (.inr j))
      left_inv := fun _ => rfl
      right_inv := by intro e; funext i; cases i <;> rfl }
  let g (e : I ⊕ J → Bool) := (∏ i, wt t (e i)) * f e
  change (∑ e, g e) = _
  rw [← E.sum_comp g, Fintype.sum_prod_type]
  unfold expect
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i : I ⊕ J, wt t (Sum.elim a b i)) * f (Sum.elim a b) =
    (∏ i : I, wt t (a i)) * ((∏ j : J, wt t (b j)) * f (Sum.elim a b))
  rw [Fintype.prod_sum_type]
  exact mul_assoc _ _ _

theorem expect_disjoint (t : A) (f : (I → Bool) → A) (g : (J → Bool) → A) :
    expect t (fun e : I ⊕ J → Bool =>
      f (fun i => e (.inl i)) * g (fun j => e (.inr j))) =
        expect t f * expect t g := by
  rw [expect_split]
  change expect t (fun a => expect t (fun b => f a * g b)) = _
  simp only [expect_const_mul, expect_mul_const]

theorem expect_product_conditioned (t : A)
    (f : (I → Bool) → (J → Bool) → A) (g : (I → Bool) → (K → Bool) → A) :
    expect t (fun e : I ⊕ (J ⊕ K) → Bool =>
      f (fun i => e (.inl i)) (fun j => e (.inr (.inl j))) *
      g (fun i => e (.inl i)) (fun k => e (.inr (.inr k)))) =
    expect t (fun a : I → Bool => expect t (f a) * expect t (g a)) := by
  rw [expect_split]
  apply congrArg (expect t)
  funext a
  exact expect_disjoint t (f a) (g a)

theorem product_choices (h : I → Bool → A) :
    (∑ e : I → Bool, ∏ i, h i (e i)) = ∏ i, (h i false + h i true) := by
  calc
    _ = ∏ i, ∑ b : Bool, h i b := by symm; apply Fintype.prod_sum
    _ = _ := by simp [add_comm]

theorem expect_forced (t : A) (S : Finset I) :
    expect t (fun e => if ∀ i ∈ S, e i = true then (1 : A) else 0) = t ^ S.card := by
  let h (i : I) (b : Bool) := if i ∈ S ∧ b = false then (0 : A) else wt t b
  calc
    _ = ∑ e : I → Bool, ∏ i, h i (e i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : ∀ i ∈ S, e i = true
      · simp only [if_pos he, mul_one]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [h, hi, he i hi]
        · simp [h, hi]
      · simp only [if_neg he, mul_zero]
        symm
        push Not at he
        obtain ⟨i, hi, hb⟩ := he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hv : e i <;> simp_all [h]
    _ = ∏ i, (if i ∈ S then t else 1) := by
      rw [product_choices]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [h, hi, wt]
    _ = t ^ S.card := by rw [← Finset.prod_filter]; simp

theorem expect_factors (t : A) (h : I → Bool → A) :
    expect t (fun e => ∏ i, h i (e i)) =
      ∏ i, ((1 - t) * h i false + t * h i true) := by
  calc
    _ = ∑ e : I → Bool, ∏ i, wt t (e i) * h i (e i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [wt, Bool.false_eq_true, if_false, if_true] using
        product_choices (fun i b => wt t b * h i b)

theorem prod_at (i : I) (p : I → A) :
    (∏ j, p j) = p i * ∏ j ∈ Finset.univ.erase i, p j := by
  calc
    _ = ∏ j ∈ insert i (Finset.univ.erase i), p j := by
      rw [Finset.insert_erase (Finset.mem_univ i)]
    _ = _ := by rw [Finset.prod_insert (by simp)]

theorem expect_stress (t : A) (x : I → A) :
    expect t (fun e : I → Bool =>
      (∑ i, if e i then x i else 0) * ∏ i, if e i then 1 + x i else 1) =
    ∑ i, (t * x i * (1 + x i)) * ∏ j ∈ Finset.univ.erase i, (1 + t * x j) := by
  let a (i : I) (b : Bool) : A := if b then x i else 0
  let h (i : I) (b : Bool) : A := if b then 1 + x i else 1
  change expect t (fun e => (∑ i, a i (e i)) * ∏ j, h j (e j)) = _
  calc
    _ = ∑ i, expect t (fun e => a i (e i) * ∏ j, h j (e j)) := by
      simpa only [Finset.sum_mul] using
        (expect_finset_sum t Finset.univ
          (fun i (e : I → Bool) => a i (e i) * ∏ j, h j (e j)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let m (j : I) (b : Bool) := if j = i then a j b * h j b else h j b
      calc
        _ = expect t (fun e => ∏ j, m j (e j)) := by
          apply congrArg (expect t)
          funext e
          rw [prod_at i (fun j => h j (e j)), prod_at i (fun j => m j (e j))]
          have hh : (∏ j ∈ Finset.univ.erase i, m j (e j)) =
              ∏ j ∈ Finset.univ.erase i, h j (e j) := by
            apply Finset.prod_congr rfl
            intro j hj
            exact if_neg (Finset.mem_erase.mp hj).1
          simp [hh, m, mul_assoc]
        _ = ∏ j, ((1 - t) * m j false + t * m j true) := expect_factors t m
        _ = _ := by
          rw [prod_at i (fun j => (1 - t) * m j false + t * m j true)]
          congr 1
          · simp [m, a, h, mul_assoc]
          · apply Finset.prod_congr rfl
            intro j hj
            have hji := (Finset.mem_erase.mp hj).1
            simp [m, hji, h] <;> ring

end DiagonalCondition

namespace BoolDiagonal

open DiagonalCondition

variable {R V : Type} [CommRing R] {r : ℕ}

noncomputable def sample (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

noncomputable def bits (d : (V ⊕ Fin r) →₀ ℕ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => d (.inr i) ≠ 0

noncomputable def oneMon (d : (V ⊕ Fin r) →₀ ℕ) (a : R) : MvPolynomial V R :=
  sample (fun _ => true) (monomial d a)

theorem sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) (e : Fin r → Bool) :
    sample e (monomial d a) =
      if ∀ i ∈ bits d, e i = true then oneMon d a else 0 := by
  classical
  by_cases h : ∀ i ∈ bits d, e i = true
  · rw [if_pos h]
    unfold oneMon sample
    rw [aeval_monomial, aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    rintro (v | i) hi
    · rfl
    · have he := h i (by simpa [bits] using Finsupp.mem_support_iff.mp hi)
      simp [he]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    have hn : d (.inr i) ≠ 0 := by simpa [bits] using hi
    unfold sample
    rw [aeval_monomial]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn)
    simp [he, hn]

noncomputable def diagonal (p : MvPolynomial (V ⊕ Fin r) R) :
    Polynomial (MvPolynomial V R) :=
  ∑ d ∈ p.support, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))

theorem diagonal_eq_expect (p : MvPolynomial (V ⊕ Fin r) R) :
    diagonal p =
      expect Polynomial.X (fun e : Fin r → Bool => Polynomial.C (sample e p)) := by
  classical
  symm
  have hm (d : (V ⊕ Fin r) →₀ ℕ) (a : R) :
      expect Polynomial.X (fun e => Polynomial.C (sample e (monomial d a))) =
        Polynomial.monomial (bits d).card (oneMon d a) := by
    calc
      _ = expect Polynomial.X (fun e : Fin r → Bool =>
          (if ∀ i ∈ bits d, e i = true then (1 : Polynomial (MvPolynomial V R)) else 0) *
            Polynomial.C (oneMon d a)) := by
        apply congrArg (expect _)
        funext e
        rw [sample_monomial]
        by_cases he : ∀ i ∈ bits d, e i = true <;> simp [he]
      _ = _ := by
        rw [expect_mul_const, expect_forced, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  have hp (e : Fin r → Bool) :
      Polynomial.C (sample e p) =
        ∑ d ∈ p.support, Polynomial.C (sample e (monomial d (p.coeff d))) := by
    rw [← map_sum, ← map_sum]
    exact congrArg Polynomial.C (congrArg (sample e) p.as_sum)
  calc
    _ = expect Polynomial.X (fun e =>
          ∑ d ∈ p.support, Polynomial.C (sample e (monomial d (p.coeff d)))) :=
      congrArg (expect _) (funext hp)
    _ = ∑ d ∈ p.support, expect Polynomial.X
          (fun e => Polynomial.C (sample e (monomial d (p.coeff d)))) :=
      expect_finset_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun d _ => hm d _

end BoolDiagonal
```
