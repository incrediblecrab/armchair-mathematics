import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


private def splitCube (A B : Type*) : Cube (A ⊕ B) ≃ Cube A × Cube B where
  toFun x := (fun a => x (.inl a), fun b => x (.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := by cases x; rfl

private def tensor {A B : Type*} (f : Cube A → ℝ) (g : Cube B → ℝ)
    (x : Cube (A ⊕ B)) : ℝ :=
  f (fun a => x (.inl a)) * g (fun b => x (.inr b))

private theorem avgEquiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : B → ℝ) : average (fun x => f (e x)) = average f := by
  classical
  simp only [average, Fintype.card_congr e, e.sum_comp]

private theorem avgTensor {A B : Type*} [Fintype A] [Fintype B]
    (f : Cube A → ℝ) (g : Cube B → ℝ) :
    average (tensor f g) = average f * average g := by
  classical
  change average (fun x => (fun z : Cube A × Cube B => f z.1 * g z.2)
    (splitCube A B x)) = _
  rw [avgEquiv]
  simp only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, mul_inv_rev]
  ring

private theorem avgAdd {A : Type*} [Fintype A] (f g : A → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

#check Finset.toLeft
#check Finset.toRight
#check Finset.toLeft_disjSum_toRight
#check Finset.disjSum_toLeft_toRight
#check Finset.prod_disjSum
#check Finset.card_disjSum
#check Fintype.prod_sum_type
#check Fintype.sum_sum_type
#check Finset.prod_univ_sum
#check Fintype.prod_sum
#check Fintype.prod_eq_prod_fiberwise
#check Fintype.prod_bool
#check Fintype.sum_bool
#check Finset.le_sup
#check Finset.sup_le
#check Finset.sum_neg_distrib
#check one_add_mul_le_pow



end Problem
