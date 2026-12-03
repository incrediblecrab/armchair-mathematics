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


noncomputable section
attribute [local instance 10] Classical.propDecidable

theorem jf_avg_map {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    average (fun x => f (e x)) = average f := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

theorem jf_avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    average f = average (fun a => average (fun b => f (a,b))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
    ← Finset.mul_sum]
  ring

theorem jf_avg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    average (fun a => average (f a)) = average (fun b => average (fun a => f a b)) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem jf_avg_mulR {α : Type*} [Fintype α] (f : α → ℝ) (r : ℝ) :
    average (fun a => f a * r) = average f * r := by
  simp only [average, ← Finset.sum_mul, mul_assoc]

theorem jf_avg_bool (f : Bool → ℝ) : average f = (f false + f true) / 2 := by
  simp [average, Fintype.sum_bool] <;> ring

def jf_aug {α : Type*} (x : Cube α) (t : Bool) : Cube (Option α)
  | none => t
  | some i => x i

def jf_augE (α : Type*) : (Cube α × Bool) ≃ Cube (Option α) where
  toFun p := jf_aug p.1 p.2
  invFun y := (fun a => y (some a), y none)
  left_inv p := rfl
  right_inv y := by funext a; cases a <;> rfl

theorem jf_avg_aug {α : Type*} [Fintype α] (f : Cube (Option α) → ℝ) :
    average f = average (fun x : Cube α => average (fun t : Bool => f (jf_aug x t))) := by
  calc
    _ = average (fun p : Cube α × Bool => f (jf_aug p.1 p.2)) :=
      (jf_avg_map (jf_augE α) f).symm
    _ = _ := jf_avg_prod _

theorem jf_avg_glue {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    average f = average (fun x : Cube α => average (fun z : Cube β => f (Sum.elim x z))) := by
  calc
    _ = average (fun p : Cube α × Cube β => f (Sum.elim p.1 p.2)) :=
      (jf_avg_map (Equiv.sumArrowEquivProdArrow α β Bool).symm f).symm
    _ = _ := jf_avg_prod _

def jf_twist {β : Type*} (t : Bool) : Cube β ≃ Cube β where
  toFun η b := if t then !(η b) else η b
  invFun η b := if t then !(η b) else η b
  left_inv η := by funext b; cases t <;> simp
  right_inv η := by funext b; cases t <;> simp

def jf_input {α β : Type*} (η : Cube β) (y : Cube (Option α)) : Cube (α ⊕ β) :=
  Sum.elim (fun a => y (some a)) (jf_twist (y none) η)

def jf_fold {α β : Type*} (f : Cube (α ⊕ β) → ℝ) (η : Cube β) (y : Cube (Option α)) : ℝ :=
  f (jf_input η y)

def jf_OddCube {α : Type*} (f : Cube α → ℝ) : Prop :=
  ∀ x, f (fun i => !(x i)) = -f x

theorem jf_fold_boolean {α β : Type*} {f : Cube (α ⊕ β) → ℝ} (hf : IsBoolean f)
    (η : Cube β) : IsBoolean (jf_fold f η) := fun y => hf (jf_input η y)

theorem jf_fold_odd {α β : Type*} {f : Cube (α ⊕ β) → ℝ} (hf : jf_OddCube f)
    (η : Cube β) : jf_OddCube (jf_fold f η) := by
  intro y
  change f _ = -f (jf_input η y)
  rw [← hf]
  apply congrArg f
  funext i
  cases i with
  | inl a => rfl
  | inr b => cases h : y none <;> simp [jf_input, jf_twist, h]

theorem jf_fold_mean {α β : Type*} [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (y : Cube (Option α)) :
    average (fun η => jf_fold f η y) =
      average (fun η : Cube β => f (Sum.elim (fun a => y (some a)) η)) :=
  jf_avg_map (jf_twist (y none)) (fun η => f (Sum.elim (fun a => y (some a)) η))

theorem jf_fold_weight {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (w : Cube (Option α) → ℝ) :
    average (fun η : Cube β => average (fun y => jf_fold f η y * w y)) =
      average (fun z : Cube α => average (fun η : Cube β => f (Sum.elim z η)) *
        ((w (jf_aug z false) + w (jf_aug z true)) / 2)) := by
  rw [jf_avg_swap, jf_avg_aug]
  congr 1
  funext z
  rw [jf_avg_bool]
  simp only [jf_avg_mulR, jf_fold_mean, jf_aug]
  ring

theorem jf_fold_coeff_mean {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (i : Option α) :
    average (fun η : Cube β => fourierCoeff (jf_fold f η) {i}) =
      match i with
      | none => 0
      | some a => fourierCoeff f {Sum.inl a} := by
  change average (fun η : Cube β => average (fun y => jf_fold f η y * character {i} y)) = _
  rw [jf_fold_weight]
  cases i with
  | none => simp [character, jf_aug, sign, average]
  | some a =>
    change _ = average (fun u => f u * character {Sum.inl a} u)
    rw [jf_avg_glue]
    have h (r : ℝ) : (r + r) / 2 = r := by ring
    simp [character, jf_aug, h, jf_avg_mulR]

theorem jf_avg_fin_sum {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    average (fun a => ∑ b, u a b) = ∑ b, average (fun a => u a b) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

theorem jf_fold_sum_mean {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    average (fun η : Cube β => singletonSum (jf_fold f η)) =
      ∑ a : α, fourierCoeff f {Sum.inl a} := by
  unfold singletonSum
  rw [jf_avg_fin_sum]
  simp_rw [jf_fold_coeff_mean]
  simp [Fintype.sum_option]

theorem jf_exists_ge_avg {α : Type*} [Fintype α] [Nonempty α] (u : α → ℝ) :
    ∃ a, average u ≤ u a := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have he : (∑ _a : α, average u) = ∑ a, u a := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, average]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  exact ⟨a, ha⟩

theorem jf_fold_exists {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    ∃ η : Cube β, (∑ a : α, fourierCoeff f {Sum.inl a}) ≤ singletonSum (jf_fold f η) := by
  simpa only [jf_fold_sum_mean] using jf_exists_ge_avg (fun η : Cube β => singletonSum (jf_fold f η))

end



end Problem
