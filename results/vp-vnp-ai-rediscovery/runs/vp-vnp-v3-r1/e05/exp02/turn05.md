```lean
namespace DiagonalCondition

variable {A I J K : Type} [CommRing A] [Fintype I] [Fintype J] [Fintype K]

def wt (t : A) (b : Bool) : A := if b then t else 1 - t

noncomputable def expect (t : A) (f : (I → Bool) → A) : A :=
  ∑ e : I → Bool, (∏ i, wt t (e i)) * f e

theorem expect_const_mul (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => c * f e) = c * expect t f := by
  classical
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

theorem expect_mul_const (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => f e * c) = expect t f * c := by
  simpa only [mul_comm c] using expect_const_mul t c f

theorem expect_split (t : A) (f : ((I ⊕ J) → Bool) → A) :
    expect t f = expect t (fun a : I → Bool =>
      expect t (fun b : J → Bool => f (Sum.elim a b))) := by
  classical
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
  classical
  calc
    _ = ∏ i, ∑ b : Bool, h i b := by
      symm
      first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
    _ = _ := by simp [Fintype.sum_bool, add_comm]

theorem expect_forced [DecidableEq I] (t : A) (S : Finset I) :
    expect t (fun e => if ∀ i ∈ S, e i = true then (1 : A) else 0) = t ^ S.card := by
  classical
  let h (i : I) (b : Bool) := if i ∈ S ∧ b = false then (0 : A) else wt t b
  calc
    _ = ∑ e : I → Bool, ∏ i, h i (e i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : ∀ i ∈ S, e i = true
      · rw [if_pos he, mul_one]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [h, hi, he i hi]
        · simp [h, hi]
      · rw [if_neg he, mul_zero]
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
```
