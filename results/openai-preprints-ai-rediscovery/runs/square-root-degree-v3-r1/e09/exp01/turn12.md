```lean
namespace SwitchedFlat

noncomputable def fourMoment (c a b : ℝ) : ℝ :=
  max (max c a) (max b ((c + a + b) / 2))

set_option maxHeartbeats 1000000 in
theorem fourMoment_exact (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (|c+a+b| + |c+a-b| + |c-a+b| + |c-a-b|) / 4 = fourMoment c a b := by
  have ab (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split_ifs with h
    · exact abs_of_nonneg h
    · exact abs_of_neg (lt_of_not_ge h)
  rw [abs_of_nonneg (show 0 ≤ c+a+b by linarith)]
  simp only [ab, fourMoment, max_def]
  split_ifs <;> linarith

private theorem maxSq {x y T : ℝ} (hx : x^2 ≤ T) (hy : y^2 ≤ T) :
    (max x y)^2 ≤ T := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem four_constructive (u v a b R : ℝ) (hv : 0 ≤ v) (huv : v ≤ u)
    (hA : u^2+a^2+b^2 ≤ R^2) (hV : u^2+v^2+b^2 ≤ R^2) :
    (fourMoment (u+v) a b)^2 ≤ R^2 + 2*u*v := by
  have hp := mul_nonneg hv (show 0 ≤ u by linarith)
  unfold fourMoment
  refine maxSq (maxSq ?_ ?_) (maxSq ?_ ?_)
  · nlinarith only [hV, sq_nonneg b]
  · nlinarith only [hA, sq_nonneg u, sq_nonneg b, hp]
  · nlinarith only [hA, sq_nonneg u, sq_nonneg a, hp]
  · have cs : ((u+v+a+b)/2)^2 ≤ u^2+v^2+a^2+b^2 := by
      nlinarith only [sq_nonneg (u-v), sq_nonneg (u-a), sq_nonneg (u-b),
        sq_nonneg (v-a), sq_nonneg (v-b), sq_nonneg (a-b)]
    nlinarith only [cs, hA, mul_nonneg hv (show 0 ≤ 2*u-v by linarith)]

theorem four_destructive (u v a b R L : ℝ) (hR : 0 < R)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : u^2+a^2+b^2 ≤ R^2) (hV : u^2+v^2+b^2 ≤ R^2)
    (hL : L^2 ≤ R^2 + 2*u*v) :
    L + fourMoment (u-v) a b ≤ 2*R := by
  have combine (s : ℝ) (hs : 2*R*s ≤ 2*R^2-2*u*v) : s ≤ 2*R-L := by
    by_contra! bad
    nlinarith only [hs, hL, sq_nonneg (L-R), mul_pos hR (sub_pos.mpr bad)]
  have small (s : ℝ) (hs : s^2 ≤ R^2-2*u*v) : s ≤ 2*R-L := by
    apply combine
    nlinarith only [hs, sq_nonneg (R-s)]
  have sos (t : ℝ) (ht : u^2+b^2+t^2 ≤ R^2) :
      (u+b)*R + 2*u*t ≤ 2*R^2 := by
    nlinarith only [ht, sq_nonneg (3*t-2*u), sq_nonneg (5*u-3*R),
      sq_nonneg (3*b-R), sq_nonneg R]
  have H : fourMoment (u-v) a b ≤ 2*R-L := by
    unfold fourMoment
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · apply small
      nlinarith only [hV, sq_nonneg b]
    · apply small
      nlinarith only [hV, sq_nonneg (u-v),
        mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]
    · apply small
      nlinarith only [hV, sq_nonneg (u-v)]
    · apply combine
      rcases le_total (2*u) R with h | h
      · nlinarith only [hA, sq_nonneg (R-u), sq_nonneg (R-a), sq_nonneg (R-b),
          mul_nonneg hv (sub_nonneg.mpr h)]
      · rcases le_total a v with hav | hva
        · have hs := sos v (by linarith only [hV])
          nlinarith only [hs, mul_nonneg hR.le (sub_nonneg.mpr hav)]
        · have hs := sos a (by linarith only [hA])
          nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hva)]
  linarith only [H]

theorem shared_pair_four_four (u v a b c d R : ℝ)
    (hR : 0 < R) (hv : 0 ≤ v) (huv : v ≤ u) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hab : u^2+a^2+b^2 ≤ R^2) (hvb : u^2+v^2+b^2 ≤ R^2)
    (hcd' : u^2+c^2+d^2 ≤ R^2) (hvd : u^2+v^2+d^2 ≤ R^2) :
    (fourMoment (u+v) a b + fourMoment (u-v) c d) / 2 ≤ R := by
  linarith only [four_destructive u v c d R _ hR hv hc hcd hcd' hvd
    (four_constructive u v a b R hv huv hab hvb)]

private theorem weighted_coeff_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (s : κ → Finset ι) (w : κ → ℝ) (A : Finset κ) :
    (∑ i ∈ A, w i * fourierCoeff f (s i)) =
      average (fun x => f x * ∑ i ∈ A, w i * character (s i) x) := by
  classical
  let c := (Fintype.card (Cube ι) : ℝ)⁻¹
  change (∑ i ∈ A, w i * (c * ∑ x, f x * character (s i) x)) =
    c * ∑ x, f x * ∑ i ∈ A, w i * character (s i) x
  calc
    _ = c * ∑ i ∈ A, ∑ x, w i * (f x * character (s i) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = c * ∑ x, ∑ i ∈ A, w i * (f x * character (s i) x) := by
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem switched_gain_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (sw : Cube ι → Bool)
    (s : κ → Finset ι) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    (∑ i, w i * fourierCoeff f (s i)) ≤
      average (fun x => if sw x then |∑ i ∈ B, w i * character (s i) x|
                        else |∑ i ∈ A, w i * character (s i) x|) := by
  classical
  let f₀ : Cube ι → ℝ := fun x => if sw x then 0 else f x
  let f₁ : Cube ι → ℝ := fun x => if sw x then f x else 0
  have splitCoeff (i : κ) : fourierCoeff f (s i) =
      fourierCoeff f₀ (s i) + fourierCoeff f₁ (s i) := by
    have splitAt (x : Cube ι) : f x * character (s i) x =
        f₀ x * character (s i) x + f₁ x * character (s i) x := by
      cases h : sw x <;> simp [f₀, f₁, h]
    simp only [fourierCoeff, average, splitAt, Finset.sum_add_distrib, mul_add]
  have trim (g : Cube ι → ℝ) (C : Finset κ)
      (hg : ∀ i, i ∉ C → fourierCoeff g (s i) = 0) :
      (∑ i, w i * fourierCoeff g (s i)) = ∑ i ∈ C, w i * fourierCoeff g (s i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ hi
    rw [hg i hi, mul_zero]
  simp only [splitCoeff, mul_add, Finset.sum_add_distrib]
  rw [trim f₀ A hA, trim f₁ B hB, weighted_coeff_eq, weighted_coeff_eq]
  unfold average
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  intro x _
  rcases hf x with hx | hx <;> cases hb : sw x <;>
    simp [f₀, f₁, hb, hx, le_abs_self, neg_le_abs]

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def xorMask (s t : Finset ι) := (s \ t) ∪ (t \ s)

theorem xorMask_empty_iff (s t : Finset ι) : xorMask s t = ∅ ↔ s = t := by
  constructor
  · intro h
    ext i
    have hi : i ∉ xorMask s t := by simp [h]
    simp only [xorMask, Finset.mem_union, Finset.mem_sdiff] at hi
    tauto
  · rintro rfl
    simp [xorMask]

theorem character_xor (s t : Finset ι) (x : Cube ι) :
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

private theorem mean_character (s : Finset ι) :
    average (character s) = if s = ∅ then 1 else 0 := by
  have H := CylinderCharge.density_character (fun _ : ι => (0 : ℝ)) s
  by_cases hs : s = ∅
  · subst s
    simpa [CylinderCharge.density] using H
  · have hc : s.card ≠ 0 := by simpa using hs
    simpa [CylinderCharge.density, hs, hc] using H

theorem character_gram (s t : Finset ι) :
    average (fun x => character s x * character t x) = if s = t then 1 else 0 := by
  simp only [character_xor, mean_character, xorMask_empty_iff]

/-- Without renormalizing the slice, this is its exact Walsh Gram entry.
The only off-diagonal entries are the pairs differing by the selector. -/
theorem selector_gram (d s t : Finset ι) (σ : ℝ) :
    average (fun x => ((1 + σ * character d x) / 2) *
      (character s x * character t x)) =
    ((if s = t then 1 else 0) + σ * (if d = xorMask s t then 1 else 0)) / 2 := by
  rw [← character_gram s t, ← character_gram d (xorMask s t)]
  have point (x : Cube ι) :
      ((1 + σ * character d x) / 2) * (character s x * character t x) =
        (character s x * character t x +
          σ * (character d x * character (xorMask s t) x)) * (2 : ℝ)⁻¹ := by
    rw [← character_xor]
    ring
  simp only [point, average, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Gram
end SwitchedFlat
```
