```lean
theorem simplex_half_box_finite_axis_test
    {ι : Type*} [Fintype ι] [Nontrivial ι]
    (v : ι → Space) (w D : ℝ) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hvv : ∀ i j, ‖v i - v j‖ ≤ D)
    (hvm : ∀ i j k, j ≠ k →
      (1 + w / 2) * ‖v i - (1 / 2 : ℝ) • (v j + v k)‖ ≤ D)
    (hmm : ∀ i j k l, i ≠ j → k ≠ l →
      (1 + w) * ‖(1 / 2 : ℝ) • (v i + v j) - (1 / 2 : ℝ) • (v k + v l)‖ ≤ D)
    (p n : ι → ℝ) (r s : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (hp₁ : ∑ i, p i = 1) (hn₁ : ∑ i, n i = 1)
    (hr : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hs : 1 / 2 ≤ s) (hs₁ : s ≤ 1)
    (hpr : ∀ i, r * p i ≤ 1 / 2) (hns : ∀ i, s * n i ≤ 1 / 2) :
    (1 + w * (r + s - 1)) * ‖(∑ i, p i • v i) - ∑ i, n i • v i‖ ≤ D := by
  classical
  let mid (i j : ι) := (1 / 2 : ℝ) • (v i + v j)
  obtain ⟨o⟩ := (inferInstance : Nonempty ι)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hvv o o)
  have extend (q : ι → ℝ) (t A : ℝ) (z : Space)
      (hq : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1)
      (ht : 1 / 2 ≤ t) (ht₁ : t ≤ 1) (hqt : ∀ i, t * q i ≤ 1 / 2)
      (hA : 0 ≤ A)
      (hv : ∀ i, (A + w / 2) * ‖v i - z‖ ≤ D)
      (hm : ∀ i j, i ≠ j → (A + w) * ‖mid i j - z‖ ≤ D) :
      (A + w * t) * ‖(∑ i, q i • v i) - z‖ ≤ D := by
    let d := (∑ i, q i • v i) - z
    let g (i : ι) := inner ℝ d (v i) - inner ℝ d z
    have ht₀ : 0 < t := by linarith
    have heval : (∑ i, q i * g i) = ‖d‖ ^ 2 := by
      calc
        _ = (∑ i, q i * inner ℝ d (v i)) - inner ℝ d z := by
          simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq₁, one_mul]
        _ = inner ℝ d ((∑ i, q i • v i) - z) := by
          simp only [inner_sub_right, inner_sum, real_inner_smul_right]
        _ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
    have upper (a : ℝ) (x : Space) (ha : 0 ≤ a) (hx : a * ‖x - z‖ ≤ D) :
        a * (inner ℝ d x - inner ℝ d z) ≤ D * ‖d‖ := by
      rw [← inner_sub_right]
      nlinarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm d (x-z)) ha,
        mul_le_mul_of_nonneg_left hx (norm_nonneg d)]
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    obtain ⟨k, hk⟩ := exists_ne i
    have hne : (Finset.univ.erase i).Nonempty :=
      ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) g hne
    have hji := (Finset.mem_erase.mp hj).1
    have hgap : 0 ≤ g i - g j := sub_nonneg.mpr (hi j (Finset.mem_univ _))
    have hmean : (∑ k, q k * g k) ≤ q i * (g i - g j) + g j := by
      have H := Finset.sum_le_sum (s := Finset.univ)
        (f := fun k => q k * (g k - g j))
        (g := fun k => if k = i then q i * (g i - g j) else 0)
        (fun k _ => by
          by_cases h : k = i
          · simp [h]
          · simp only [if_neg h]
            exact mul_nonpos_of_nonneg_of_nonpos (hq k)
              (sub_nonpos.mpr (hjmax k (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))))
      have H' : (∑ k, q k * (g k - g j)) ≤ q i * (g i - g j) := by simpa using H
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq₁, one_mul] at H'
      linarith
    have hscaled : t * (∑ k, q k * g k) ≤ t * g j + (g i - g j) / 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hmean ht₀.le,
        mul_le_mul_of_nonneg_right (hqt i) hgap]
    have h₀ : (A + w / 2) * g i ≤ D * ‖d‖ :=
      upper _ _ (by positivity) (hv i)
    have h₁ : (A + w) * ((g i + g j) / 2) ≤ D * ‖d‖ := by
      have H := upper _ _ (add_nonneg hA hw) (hm i j hji.symm)
      dsimp only [mid] at H
      rw [real_inner_smul_right, inner_add_right] at H
      dsimp only [g]
      linarith only [H]
    have hT : t * ((A + w*t) * (∑ k, q k * g k)) ≤ t * (D * ‖d‖) := by
      have H₀ := mul_le_mul_of_nonneg_left h₀
        (mul_nonneg ht₀.le (show 0 ≤ 2 - 2*t by linarith))
      have H₁ := mul_le_mul_of_nonneg_left h₁
        (mul_nonneg ht₀.le (show 0 ≤ 2*t - 1 by linarith))
      have HC := mul_nonneg (mul_nonneg hA hgap)
        (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht₁))
      nlinarith only [H₀, H₁, HC,
        mul_le_mul_of_nonneg_left hscaled (add_nonneg hA (mul_nonneg hw ht₀.le))]
    rw [heval] at hT
    change (A + w*t) * ‖d‖ ≤ D
    by_contra! hbad
    have hd : 0 < ‖d‖ := by
      by_contra! hz
      rw [le_antisymm hz (norm_nonneg d), mul_zero] at hbad
      exact (not_lt_of_ge hD) hbad
    nlinarith only [hT, mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hbad hd) ht₀]
  let N := ∑ i, n i • v i
  have hverts (i : ι) : (1 - w + w*s + w/2) * ‖v i - N‖ ≤ D := by
    rw [norm_sub_rev, show 1 - w + w*s + w/2 = (1-w/2) + w*s by ring]
    apply extend n s (1-w/2) (v i) hn hn₁ hs hs₁ hns (by linarith)
    · intro j
      rw [show (1-w/2) + w/2 = 1 by ring, one_mul]
      exact hvv j i
    · intro j k hjk
      rw [show (1-w/2) + w = 1+w/2 by ring, norm_sub_rev]
      exact hvm i j k hjk
  have hmids (i j : ι) (hij : i ≠ j) : (1 - w + w*s + w) * ‖mid i j - N‖ ≤ D := by
    rw [norm_sub_rev, show 1 - w + w*s + w = 1 + w*s by ring]
    exact extend n s 1 (mid i j) hn hn₁ hs hs₁ hns zero_le_one
      (fun k => hvm k i j hij) (fun k l hkl => hmm k l i j hkl hij)
  rw [show 1 + w*(r+s-1) = (1-w+w*s) + w*r by ring]
  exact extend p r (1-w+w*s) N hp hp₁ hr hr₁ hpr
    (add_nonneg (sub_nonneg.mpr hw₁) (mul_nonneg hw (by linarith))) hverts hmids
```
