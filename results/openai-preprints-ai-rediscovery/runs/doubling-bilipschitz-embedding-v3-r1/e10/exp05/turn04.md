```lean
namespace CyclicTent

theorem tent_kernel {G : Type*} [Fintype G] [AddCommGroup G]
    (l : G → ℝ) (hl : ∀ x, 0 ≤ l x)
    (revTri : ∀ y h, |l (y-h) - l y| ≤ l h)
    (u C : ℝ) (hu : 0 < u) (hC : 0 ≤ C)
    (A B : Finset G) (hne : A.Nonempty)
    (innerBall : ∀ y ∈ A, l y ≤ u/2)
    (outerBall : ∀ y, l y < 2*u → y ∈ B)
    (volumeRatio : (B.card : ℝ) ≤ C * A.card) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      (∀ y, p y ≠ 0 → l y < u) ∧
      ∀ h, l h ≤ u →
        (∀ y, p (y-h) ≠ p y → l y < 2*u) ∧
          (∑ y, |p (y-h) - p y|) ≤ (2*C/u) * l h := by
  classical
  let w (y : G) := max (u - l y) 0
  let Z := ∑ y, w y
  have hw (y : G) : 0 ≤ w y := le_max_right .. 
  have van (y : G) (hy : u ≤ l y) : w y = 0 :=
    max_eq_right (sub_nonpos.mpr hy)
  have mass : (A.card : ℝ) * (u/2) ≤ Z := calc
    _ = ∑ _y ∈ A, u/2 := by simp
    _ ≤ ∑ y ∈ A, w y := by
      apply Finset.sum_le_sum
      intro y hy
      exact (show u/2 ≤ u - l y by linarith [innerBall y hy]).trans (le_max_left ..)
    _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun y _ _ => hw y)
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos hc (by positivity)) mass
  refine ⟨fun y => w y / Z, fun y => div_nonneg (hw y) hZ.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro y hy
    by_contra! h
    exact hy (by simp [van y h])
  · intro h hh
    have supp (y : G) (hd : w (y-h) ≠ w y) : l y < 2*u := by
      by_contra! hout
      have hb := (abs_le.mp (revTri y h)).1
      exact hd ((van _ (by linarith)).trans (van _ (by linarith)).symm)
    have diff (y : G) : |w (y-h) - w y| ≤ l h := by
      obtain ⟨L, R⟩ := abs_le.mp (revTri y h)
      have N := hl h
      simp only [w, max_def]
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have tv : (∑ y, |w (y-h) - w y|) ≤ (B.card : ℝ) * l h := calc
      _ = ∑ y ∈ B, |w (y-h) - w y| := by
        symm
        apply Finset.sum_subset (Finset.subset_univ B)
        intro y _ hy
        have eqw : w (y-h) = w y := by
          by_contra hd
          exact hy (outerBall y (supp y hd))
        simp [eqw]
      _ ≤ ∑ _y ∈ B, l h := Finset.sum_le_sum (fun y _ => diff y)
      _ = _ := by simp
    constructor
    · intro y hd
      exact supp y (fun he => hd (by rw [he]))
    · simp_rw [← sub_div, abs_div, abs_of_pos hZ]
      rw [← Finset.sum_div]
      apply (div_le_iff₀ hZ).mpr
      calc
        _ ≤ (B.card : ℝ) * l h := tv
        _ ≤ (C * A.card) * l h := mul_le_mul_of_nonneg_right volumeRatio (hl h)
        _ = (2*C/u * l h) * ((A.card : ℝ) * (u/2)) := by
          field_simp [hu.ne']
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)

end CyclicTent
```
