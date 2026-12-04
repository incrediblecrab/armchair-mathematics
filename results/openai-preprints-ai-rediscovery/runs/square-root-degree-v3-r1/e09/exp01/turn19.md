```lean
namespace SwitchGram

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def xorMask (s t : Finset ι) := (s \ t) ∪ (t \ s)

private theorem xor_empty (s t : Finset ι) : xorMask s t = ∅ ↔ s = t := by
  constructor
  · intro h
    ext i
    have hi : i ∉ xorMask s t := by simp [h]
    simp only [xorMask, Finset.mem_union, Finset.mem_sdiff] at hi
    tauto
  · rintro rfl
    simp [xorMask]

theorem char_mul (s t : Finset ι) (x : Cube ι) :
    character s x * character t x = character (xorMask s t) x := by
  classical
  have mask (u : Finset ι) :
      (∏ i : ι, if i ∈ u then sign (x i) else 1) = character u x := by
    rw [← Finset.prod_filter]
    simp [character]
  rw [← mask, ← mask, ← mask, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    cases hx : x i <;> simp [xorMask, hs, ht, sign]

private theorem mean_char (s : Finset ι) :
    average (character s) = if s = ∅ then 1 else 0 := by
  have H := CylinderCharge.density_character (fun _ : ι => (0 : ℝ)) s
  by_cases hs : s = ∅
  · subst s
    simpa [CylinderCharge.density] using H
  · have hc : s.card ≠ 0 := by simpa using hs
    simpa [CylinderCharge.density, hs, hc] using H

theorem gram (s t : Finset ι) :
    average (fun x => character s x * character t x) = if s = t then 1 else 0 := by
  simp only [char_mul, mean_char, xor_empty]

theorem sliced_entry (d s t : Finset ι) (σ : ℝ) :
    average (fun x => ((1 + σ * character d x) / 2) *
      (character s x * character t x)) =
    ((if s = t then 1 else 0) + σ * (if d = xorMask s t then 1 else 0)) / 2 := by
  rw [← gram s t, ← gram d (xorMask s t)]
  have point (x : Cube ι) :
      ((1 + σ * character d x) / 2) * (character s x * character t x) =
        (character s x * character t x +
          σ * (character d x * character (xorMask s t) x)) * (2 : ℝ)⁻¹ := by
    rw [← char_mul]
    ring
  simp only [point, average, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end

private theorem linAvg {α κ : Type*} [Fintype α]
    (A : Finset κ) (w : κ → ℝ) (g : κ → α → ℝ) :
    (∑ i ∈ A, w i * average (g i)) =
      average (fun x => ∑ i ∈ A, w i * g i x) := by
  classical
  unfold average
  calc
    _ = ∑ i ∈ A, (Fintype.card α : ℝ)⁻¹ * (∑ x, w i * g i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

private theorem addAvg {α : Type*} [Fintype α] (v t : α → ℝ) :
    average (fun x => v x + t x) = average v + average t := by
  simp only [average, Finset.sum_add_distrib, mul_add]

private theorem expandSq {α κ : Type*} [Fintype α]
    (m : α → ℝ) (g : κ → α → ℝ) (w : κ → ℝ) (A : Finset κ) :
    average (fun x => m x * (∑ i ∈ A, w i * g i x)^2) =
      ∑ i ∈ A, w i * ∑ j ∈ A, w j * average (fun x => m x * (g i x * g j x)) := by
  have point (x : α) :
      m x * (∑ i ∈ A, w i * g i x)^2 =
        ∑ i ∈ A, w i * ∑ j ∈ A, w j * (m x * (g i x * g j x)) := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [point]
  rw [← linAvg]
  apply Finset.sum_congr rfl
  intro i _
  rw [← linAvg]

private theorem avgSq {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    (average v)^2 ≤ average (fun x => (v x)^2) := by
  classical
  let c : ℝ := Fintype.card α
  let m := average v
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have he : c * m = ∑ x, v x := by
    change c * (c⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hv : 0 ≤ ∑ x : α, ((v x)^2 - (2*m)*v x + m^2) := by
    apply Finset.sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (v x - m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  change 0 ≤ (∑ x, (v x)^2) - (2*m)*(∑ x, v x) + c*m^2 at hv
  rw [← he] at hv
  change m^2 ≤ c⁻¹ * (∑ x, (v x)^2)
  apply le_of_mul_le_mul_left (a := c) _ hc
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  nlinarith only [hv]

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def score (s : κ → Finset ι) (w : κ → ℝ) (A : Finset κ) (x : Cube ι) : ℝ :=
  ∑ i ∈ A, w i * character (s i) x

noncomputable def pairTerm (d : Finset ι) (s : κ → Finset ι) (w : κ → ℝ)
    (A : Finset κ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, if d = xorMask (s i) (s j) then w i * w j else 0

theorem slice_square (d : Finset ι) (s : κ → Finset ι) (hs : Function.Injective s)
    (w : κ → ℝ) (A : Finset κ) (σ : ℝ) :
    2 * average (fun x => ((1 + σ * character d x) / 2) * (score s w A x)^2) =
      (∑ i ∈ A, (w i)^2) + σ * pairTerm d s w A := by
  classical
  have diag : (∑ i ∈ A, ∑ j ∈ A, if i = j then (w i)^2 else 0) =
      ∑ i ∈ A, (w i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, ((if i = j then (w i)^2 else 0) +
          σ * (if d = xorMask (s i) (s j) then w i * w j else 0)) := by
      simp only [score, expandSq, sliced_entry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        by_cases h : d = xorMask (s i) (s i) <;> simp [h] <;> ring
      · have hne : s i ≠ s j := fun e => hij (hs e)
        by_cases h : d = xorMask (s i) (s j) <;> simp [hne, hij, h] <;> ring
    _ = _ := by simp only [Finset.sum_add_distrib, diag, pairTerm, Finset.mul_sum]

theorem switched_square (sw : Cube ι → Bool) (d : Finset ι)
    (hp : ∀ x, sign (sw x) = character d x)
    (s : κ → Finset ι) (hs : Function.Injective s) (w : κ → ℝ) (A B : Finset κ) :
    2 * average (fun x => (if sw x then score s w B x else score s w A x)^2) =
      (∑ i ∈ A, (w i)^2) + (∑ i ∈ B, (w i)^2) +
      (pairTerm d s w A - pairTerm d s w B) := by
  have pt (x : Cube ι) :
      (if sw x then score s w B x else score s w A x)^2 =
        ((1 + (1:ℝ) * character d x) / 2) * (score s w A x)^2 +
        ((1 + (-1:ℝ) * character d x) / 2) * (score s w B x)^2 := by
    rw [← hp x]
    cases h : sw x <;> norm_num [sign]
  simp only [pt]
  rw [addAvg, mul_add, slice_square d s hs w A 1, slice_square d s hs w B (-1)]
  ring

private theorem coeff_as_average (f : Cube ι → ℝ) (S : Finset ι) :
    fourierCoeff f S = average (fun x => f x * character S x) := by
  unfold fourierCoeff
  exact congrArg (fun J : Fintype (Cube ι) =>
    @average _ J (fun x => f x * character S x)) (Subsingleton.elim _ _)

private theorem coeffs_score (f : Cube ι → ℝ) (s : κ → Finset ι)
    (w : κ → ℝ) (A : Finset κ) :
    (∑ i ∈ A, w i * fourierCoeff f (s i)) = average (fun x => f x * score s w A x) := by
  simp only [coeff_as_average]
  rw [linAvg]
  apply congrArg average
  funext x
  rw [score, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Twice the squared gain is bounded by the two branch costs plus the signed
difference of their selector-pair corrections. No completeness of the branch
flats is assumed, and the `s i` can be translated spectral axes. -/
theorem switched_coeff_bound [Fintype κ] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (sw : Cube ι → Bool) (d : Finset ι) (hp : ∀ x, sign (sw x) = character d x)
    (s : κ → Finset ι) (hs : Function.Injective s) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    2 * (∑ i, w i * fourierCoeff f (s i))^2 ≤
      (∑ i ∈ A, (w i)^2) + (∑ i ∈ B, (w i)^2) +
      (pairTerm d s w A - pairTerm d s w B) := by
  let f₀ : Cube ι → ℝ := fun x => if sw x then 0 else f x
  let f₁ : Cube ι → ℝ := fun x => if sw x then f x else 0
  let Y (x : Cube ι) := if sw x then score s w B x else score s w A x
  have splitCoeff (i : κ) : fourierCoeff f (s i) =
      fourierCoeff f₀ (s i) + fourierCoeff f₁ (s i) := by
    have splitAt (x : Cube ι) : f x * character (s i) x =
        f₀ x * character (s i) x + f₁ x * character (s i) x := by
      cases h : sw x <;> simp [f₀, f₁, h]
    simp only [coeff_as_average, average, splitAt, Finset.sum_add_distrib, mul_add]
  have trim (g : Cube ι → ℝ) (C : Finset κ)
      (hg : ∀ i, i ∉ C → fourierCoeff g (s i) = 0) :
      (∑ i, w i * fourierCoeff g (s i)) = ∑ i ∈ C, w i * fourierCoeff g (s i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ hi
    rw [hg i hi, mul_zero]
  have gain : (∑ i, w i * fourierCoeff f (s i)) = average (fun x => f x * Y x) := by
    simp only [splitCoeff, mul_add, Finset.sum_add_distrib]
    rw [trim f₀ A hA, trim f₁ B hB, coeffs_score f₀, coeffs_score f₁, ← addAvg]
    apply congrArg average
    funext x
    cases h : sw x <;> simp [Y, f₀, f₁, h]
  have sq (x : Cube ι) : (f x * Y x)^2 = (Y x)^2 := by
    rcases hf x with h | h <;> simp [h]
  have H := avgSq (fun x => f x * Y x)
  simp only [sq] at H
  have E : 2 * average (fun x => (Y x)^2) = _ := switched_square sw d hp s hs w A B
  rw [gain]
  linarith only [H, E]

end
end SwitchGram
```
