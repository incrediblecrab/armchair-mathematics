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

theorem jf_sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem jf_sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

theorem jf_kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ∏ i ∈ s, (sign (x i) * sign (y i)) := by
          simp [character, Finset.prod_mul_distrib]
    _ = ∏ i : ι, (1 + sign (x i) * sign (y i)) := by
          simp [add_comm (1 : ℝ), Finset.prod_add]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [jf_sign_mul_self, Cube, Fintype.card_pi] <;> norm_num
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem jf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    have : Nonempty (Cube ι) := ⟨fun _ => false⟩
    positivity
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
          simp only [fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_kernel]
      simp [mul_ite] <;> field_simp <;> ring

theorem jf_parseval_pair {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) :
    (∑ s : Finset ι, fourierCoeff f s * fourierCoeff g s) =
      average (fun x => f x * g x) := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ x : Cube ι, f x * (fourierCoeff g s * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          change ((_⁻¹ * ∑ x, f x * character s x) * fourierCoeff g s) = _
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_inversion] <;> rfl

def jf_flip {ι : Type*} (i : ι) : Cube ι ≃ Cube ι where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem jf_flip_twice {ι : Type*} (i : ι) (x : Cube ι) :
    jf_flip i (jf_flip i x) = x := (jf_flip i).left_inv x

theorem jf_char_flip {ι : Type*} (i : ι) (s : Finset ι) (x : Cube ι) :
    character s (jf_flip i x) = if i ∈ s then -character s x else character s x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert j s hj ih =>
    have hins (y : Cube ι) : character (insert j s) y = sign (y j) * character s y := by
      simp [character, hj]
    rw [hins, hins, ih]
    by_cases h : j = i
    · subst j; simp [hj, jf_flip, jf_sign_not]
    · by_cases hi : i ∈ s <;> simp [h, Ne.symm h, hi, jf_flip]

theorem jf_coeff_flip {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    fourierCoeff (fun x => f (jf_flip i x)) s =
      if i ∈ s then -fourierCoeff f s else fourierCoeff f s := by
  classical
  change _⁻¹ * (∑ x, f (jf_flip i x) * character s x) = _
  rw [← (jf_flip i).sum_comp (fun x => f (jf_flip i x) * character s x)]
  simp_rw [jf_flip_twice, jf_char_flip]
  by_cases hi : i ∈ s <;> simp [hi, fourierCoeff, average, Finset.sum_neg_distrib]

def jf_D {ι : Type*} (f : Cube ι → ℝ) (i : ι) (x : Cube ι) : ℝ :=
  (f x - f (jf_flip i x)) / 2

theorem jf_coeff_D {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    fourierCoeff (jf_D f i) s = if i ∈ s then fourierCoeff f s else 0 := by
  classical
  calc
    _ = (fourierCoeff f s - fourierCoeff (fun x => f (jf_flip i x)) s) / 2 := by
      simp only [fourierCoeff, average, jf_D, div_mul_eq_mul_div, sub_mul, Finset.sum_div,
        Finset.sum_sub_distrib]
      ring
    _ = _ := by rw [jf_coeff_flip]; split <;> ring

theorem jf_singleton_influence {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hf : IsBoolean f) (i : ι) :
    |fourierCoeff f {i}| ≤ ∑ s : Finset ι, if i ∈ s then (fourierCoeff f s)^2 else 0 := by
  classical
  have hsingle : fourierCoeff (jf_D f i) {i} = fourierCoeff f {i} := by
    simp [jf_coeff_D]
  calc
    _ = |fourierCoeff (jf_D f i) {i}| := by rw [hsingle]
    _ ≤ average (fun x => jf_D f i x * jf_D f i x) := by
      unfold fourierCoeff average
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Cube ι) : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro x _
      rcases hf x with h | h <;> rcases hf (jf_flip i x) with h' | h' <;>
        cases b : x i <;> norm_num [jf_D, h, h', character, b, sign]
    _ = _ := by
      rw [← jf_parseval_pair]
      apply Finset.sum_congr rfl
      intro s _
      rw [jf_coeff_D]
      split_ifs <;> ring

#check Finset.card_filter_le
#check Finset.sum_ite_irrel
#check Finset.sum_boole
#check Finset.sum_const_zero
#check Finset.sum_const
#check Finset.sum_filter
#check Finset.sum_union
#check Finset.sum_sdiff
#check Finset.exists_le_of_sum_le
#check Fintype.sum_prod_type
#check Fintype.sum_sum_type
#check Equiv.sumArrowEquivProdArrow

end



end Problem
