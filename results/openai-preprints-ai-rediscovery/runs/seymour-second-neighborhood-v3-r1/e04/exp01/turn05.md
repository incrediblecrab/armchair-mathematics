```lean
namespace TwoTailRatio

private theorem blocked {p a b : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : p*a + (1-p)*b ≤ 0) (ha : 0 < a) : b ≤ 0 := by
  by_contra! hb
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0] at h
    linarith
  · linarith [mul_pos h0 ha, mul_nonneg (sub_nonneg.mpr hq) hb.le]

theorem ratio_iff {T : Type*} (a b : T → ℝ) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ t, p*a t + (1-p)*b t ≤ 0) ↔
      (∀ t, 0 < a t → b t ≤ 0) ∧
      (∀ i j, 0 < a i → 0 < b j → a i * b j ≤ b i * a j) := by
  constructor
  · rintro ⟨p, hp, hq, ht⟩
    have single (i : T) := blocked hp hq (ht i)
    refine ⟨single, ?_⟩
    intro i j hi hj
    have hbi := single i hi
    have haj : a j ≤ 0 := le_of_not_gt fun h => (not_lt_of_ge (single j h)) hj
    have di : 0 < a i - b i := by linarith
    have dj : 0 < b j - a j := by linarith
    have lo : b j / (b j - a j) ≤ p := (div_le_iff₀ dj).mpr (by nlinarith [ht j])
    have up : p ≤ -b i / (a i - b i) := (le_div_iff₀ di).mpr (by nlinarith [ht i])
    have h := (div_le_div_iff₀ dj di).mp (lo.trans up)
    nlinarith
  · rintro ⟨single, cross⟩
    have opposite (j : T) (hj : 0 < b j) : a j ≤ 0 :=
      le_of_not_gt fun h => (not_lt_of_ge (single j h)) hj
    let L : Set ℝ := {x | x = 0 ∨ ∃ j, 0 < b j ∧ x = b j / (b j - a j)}
    have base : (0 : ℝ) ∈ L := Or.inl rfl
    have bound : ∀ x ∈ L, x ≤ (1 : ℝ) := by
      intro x hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · norm_num
      · have ha := opposite j hj
        apply (div_le_iff₀ (by linarith : 0 < b j - a j)).mpr
        linarith
    have hbdd : BddAbove L := ⟨1, bound⟩
    let p : ℝ := sSup L
    have hp : 0 ≤ p := le_csSup hbdd base
    have hq : p ≤ 1 := csSup_le ⟨0, base⟩ bound
    refine ⟨p, hp, hq, ?_⟩
    intro i
    by_cases hi : 0 < a i
    · have hbi := single i hi
      have di : 0 < a i - b i := by linarith
      have up : p ≤ -b i / (a i - b i) := by
        apply csSup_le ⟨0, base⟩
        intro x hx
        rcases hx with rfl | ⟨j, hj, rfl⟩
        · exact div_nonneg (neg_nonneg.mpr hbi) di.le
        · have haj := opposite j hj
          apply (div_le_div_iff₀ (by linarith : 0 < b j - a j) di).mpr
          nlinarith [cross i j hi hj]
      have h := (le_div_iff₀ di).mp up
      nlinarith
    · by_cases hj : 0 < b i
      · have di : 0 < b i - a i := by linarith [opposite i hj]
        have mem : b i / (b i - a i) ∈ L := Or.inr ⟨i, hj, rfl⟩
        have lo : b i / (b i - a i) ≤ p := le_csSup hbdd mem
        have h := (div_le_iff₀ di).mp lo
        nlinarith
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hi))
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) (le_of_not_gt hj))

theorem common_ratio_of_blocked_pairs {T : Type*} (a b : T → ℚ)
    (h : ∀ i j (x y : ℚ), 0 ≤ x → 0 ≤ y →
      0 < x*a i + y*a j → x*b i + y*b j ≤ 0) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i, p*(a i : ℝ) + (1-p)*(b i : ℝ) ≤ 0 := by
  have single (i : T) (hi : 0 < a i) : b i ≤ 0 := by
    simpa using h i i 1 0 (by norm_num) le_rfl (by simpa using hi)
  apply (ratio_iff (fun i => (a i : ℝ)) (fun i => (b i : ℝ))).mpr
  constructor
  · intro i hi
    have hai : 0 < a i := by exact_mod_cast hi
    exact_mod_cast single i hai
  · intro i j hi hj
    have hai : 0 < a i := by exact_mod_cast hi
    have hbj : 0 < b j := by exact_mod_cast hj
    have hbi := single i hai
    have haj : a j ≤ 0 := le_of_not_gt fun ha => (not_lt_of_ge (single j ha)) hbj
    suffices a i * b j ≤ b i * a j by exact_mod_cast this
    by_contra! hn
    have hz := h i j (b j - a j) (a i - b i) (by linarith) (by linarith)
      (by nlinarith)
    nlinarith

end TwoTailRatio
```
