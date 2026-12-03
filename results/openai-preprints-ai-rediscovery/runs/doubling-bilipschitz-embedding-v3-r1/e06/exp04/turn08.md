```lean
namespace BookBoundary

def Page (z R D x : ℝ) : Prop :=
  R ≤ |x| ∧ |x| ≤ D * R ∧ R ≤ |x - z| ∧ |x - z| ≤ D * R

theorem page_iff (z R D : ℝ) (hz : 0 ≤ z) (hR : 0 ≤ R) (hD : 1 ≤ D) :
    (∃ x, Page z R D x) ↔
      z ≤ (D - 1) * R ∨ (2 * R ≤ z ∧ z ≤ 2 * D * R) := by
  constructor
  · rintro ⟨x, h₁, h₂, h₃, h₄⟩
    by_cases h : x ≤ 0
    · left
      rw [abs_of_nonpos h] at h₁
      rw [abs_of_nonpos (show x - z ≤ 0 by linarith)] at h₄
      linarith
    rw [abs_of_nonneg (le_of_not_ge h)] at h₁ h₂
    by_cases h' : x ≤ z
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h₃ h₄
      exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h'))] at h₃
      exact Or.inl (by linarith)
  · rintro (h | ⟨hl, hu⟩)
    · refine ⟨-R, ?_⟩
      unfold Page
      rw [abs_neg, abs_of_nonneg hR, abs_of_nonpos (show -R - z ≤ 0 by linarith)]
      have hh := mul_le_mul_of_nonneg_right hD hR
      exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
    · refine ⟨z / 2, ?_⟩
      unfold Page
      rw [abs_of_nonneg (by linarith : 0 ≤ z / 2),
        abs_of_nonpos (by linarith : z / 2 - z ≤ 0)]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def Fits {I : Type*} (R : I → ℝ) (D : ℝ) : Prop :=
  ∃ z : ℝ, 1 ≤ z ∧ z ≤ D ∧ ∃ f : I → ℝ, ∀ i, Page z (R i) D (f i)

theorem fits_iff {I : Type*} (R : I → ℝ) (D : ℝ) (hR : ∀ i, 0 ≤ R i) (hD : 1 ≤ D) :
    Fits R D ↔ ∃ z : ℝ, 1 ≤ z ∧ z ≤ D ∧
      ∀ i, z ≤ (D - 1) * R i ∨ (2 * R i ≤ z ∧ z ≤ 2 * D * R i) := by
  constructor
  · rintro ⟨z, h₁, h₂, f, hf⟩
    exact ⟨z, h₁, h₂, fun i =>
      (page_iff _ _ _ (by linarith) (hR i) hD).mp ⟨f i, hf i⟩⟩
  · rintro ⟨z, h₁, h₂, h⟩
    have hex (i : I) := (page_iff _ _ _ (by linarith : 0 ≤ z) (hR i) hD).mpr (h i)
    choose f hf using hex
    exact ⟨z, h₁, h₂, f, hf⟩

theorem fits_three {I : Type*} (R : I → ℝ) (hR : ∀ i, 1 / 2 ≤ R i) :
    Fits R 3 := by
  apply (fits_iff _ _ (fun i => by linarith [hR i]) (by norm_num)).mpr
  exact ⟨1, le_rfl, by norm_num, fun i => Or.inl (by linarith [hR i])⟩

noncomputable def radius (N : ℕ) (i : Fin (2*N+1)) : ℝ :=
  ((N : ℝ) + (i.val : ℝ) + 1) / (2 * (N : ℝ))

theorem radius_half (N : ℕ) (hN : 0 < N) (i : Fin (2*N+1)) :
    1 / 2 ≤ radius N i := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold radius
  apply (le_div_iff₀ (by positivity)).mpr
  have hi : (0 : ℝ) ≤ i.val := by positivity
  linarith

theorem grid_excludes (D : ℝ) (hD : 1 ≤ D) (h₃ : D < 3)
    (N : ℕ) (hN : 0 < N) (hgap : D - 1 < (3 - D) * (N : ℝ)) :
    ¬ Fits (radius N) D := by
  intro fit
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨z, hz, hz', hall⟩ := (fits_iff _ _
    (fun i => by linarith [radius_half N hN i]) hD).mp fit
  let j := ⌊(N : ℝ) * (z - 1)⌋₊
  have hlow : (j : ℝ) ≤ (N : ℝ) * (z - 1) :=
    Nat.floor_le (mul_nonneg hn.le (sub_nonneg.mpr hz))
  have hupp : (N : ℝ) * (z - 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have small : (j : ℝ) ≤ 2 * (N : ℝ) := by
    linarith only [hlow, mul_nonneg hn.le (show 0 ≤ 3 - z by linarith)]
  have hj : j ≤ 2*N := by exact_mod_cast small
  let i : Fin (2*N+1) := ⟨j, by omega⟩
  have eqR : 2 * (N : ℝ) * radius N i = (N : ℝ) + (j : ℝ) + 1 := by
    change 2 * (N : ℝ) * (((N : ℝ) + (j : ℝ) + 1) / (2 * (N : ℝ))) = _
    field_simp [ne_of_gt hn]
  rcases hall i with bad | ⟨bad, _⟩
  · have hh := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2 * (N : ℝ) by positivity)
    have hp := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hD)
    have hzn : (3 - D) * (N : ℝ) ≤ (3 - D) * ((N : ℝ) * z) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith only [mul_nonneg hn.le (sub_nonneg.mpr hz)]
    have he := congrArg (fun w : ℝ => (D - 1) * w) eqR
    dsimp only at he
    linarith only [hh, hp, hgap, hzn, he]
  · have hh := mul_le_mul_of_nonneg_left bad hn.le
    linarith only [hh, eqR, hupp]

end BookBoundary
```
