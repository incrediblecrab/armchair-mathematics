```lean
namespace DiagonalCondition

variable {A I J K : Type} [CommRing A] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def wt (t : A) (b : Bool) : A := if b then t else 1 - t

noncomputable def expect (t : A) (f : (I → Bool) → A) : A :=
  ∑ e : I → Bool, (∏ i, wt t (e i)) * f e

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
  dsimp [g, E]
  rw [Fintype.prod_sum_type]
  simp [mul_assoc]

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
    _ = ∏ i, ∑ b : Bool, h i b := by
      symm
      first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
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

end DiagonalCondition

namespace ConditioningStress

noncomputable def core (F : Type) [Field F] (r : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r) F :=
  ∑ i : Fin r, X (.inl i) * X (.inr i)

noncomputable def residual (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (Fin r) F :=
  ∑ i : Fin r, if e i then X i else 0

theorem condition_core (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) :
    aeval (Sum.elim (X : Fin r → MvPolynomial (Fin r) F)
      (fun i => if e i then 1 else 0)) (core F r) = residual F e := by
  rw [core, map_sum, residual]
  apply Finset.sum_congr rfl
  intro i _
  cases he : e i <;> simp [he]

theorem probe (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) (i : Fin r) :
    MvPolynomial.eval (fun j => if j = i then (1 : F) else 0) (residual F e) =
      if e i then 1 else 0 := by
  rw [residual, map_sum, Finset.sum_eq_single i]
  · cases he : e i <;> simp [he]
  · intro j _ hji
    cases he : e j <;> simp [he, hji]
  · simp

theorem residual_injective (F : Type) [Field F] (r : ℕ) :
    Function.Injective (residual F (r := r)) := by
  intro e f hef
  funext i
  have h := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : F) else 0)) hef
  rw [probe, probe] at h
  cases he : e i <;> cases hf : f i <;> simp_all

noncomputable def states (F : Type) [Field F] (r : ℕ) : Finset (MvPolynomial (Fin r) F) := by
  classical
  exact Finset.univ.image (residual F (r := r))

theorem card_states (F : Type) [Field F] (r : ℕ) : (states F r).card = 2 ^ r := by
  classical
  rw [states, Finset.card_image_of_injective _ (residual_injective F r)]
  simp

end ConditioningStress
```
