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
    cases hx : x i <;> simp [xorMask, hs, ht, sign, hx]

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
      rw [hs.eq_iff]
      by_cases h : i = j
      · subst j
        split_ifs <;> ring
      · simp only [if_neg h]
        split_ifs <;> ring
    _ = _ := by simp only [Finset.sum_add_distrib, diag, pairTerm, Finset.mul_sum]

/-- For *any* pair of branch-axis lists, including punctured spectra, the
entire correction to the diagonal cost consists of unmatched selector pairs.
The weights may have either sign; the lists may overlap. -/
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
  have addAvg (v t : Cube ι → ℝ) :
      average (fun x => v x + t x) = average v + average t := by
    simp only [average, Finset.sum_add_distrib, mul_add]
  simp only [pt, addAvg, mul_add, slice_square d s hs, one_mul, neg_one_mul]
  ring

end
end SwitchGram
```
