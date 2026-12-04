```lean
namespace EtaCrossings

open Complex Set

theorem accelerated_eta_majorant {σ : ℝ} (hσ : -1 < σ) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-σ - 2)) ∧
    ∀ (s : ℂ), σ ≤ s.re → ∀ j : ℕ,
      let a : ℝ := 2 * (j : ℝ) + 1
      ‖(a : ℂ) ^ (-s) - 2 * ((a + 1 : ℝ) : ℂ) ^ (-s) +
          ((a + 2 : ℝ) : ℂ) ^ (-s)‖ ≤
        ‖s‖ * ‖s + 1‖ * ((j : ℝ) + 1) ^ (-σ - 2) := by
  constructor
  · have h : Summable (fun n : ℕ => (n : ℝ) ^ (-σ - 2)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h' : Summable (fun n : ℕ => (↑(n + 1) : ℝ) ^ (-σ - 2)) :=
      (summable_nat_add_iff 1).2 h
    simpa only [Nat.cast_add, Nat.cast_one] using h'
  · intro s hs j
    by_cases hs₀ : s = 0
    · subst s
      norm_num
    let a : ℝ := 2 * (j : ℝ) + 1
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have ha : (j : ℝ) + 1 ≤ a := by dsimp [a]; linarith
    have ha₀ : 0 < a := by linarith
    have hs₁ : -s - 1 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at hr
      linarith
    let f := fun y : ℝ => (y : ℂ) ^ (-s)
    let D := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1)
    let A := fun y : ℝ => -s * ((-s - 1) * (y : ℂ) ^ (-s - 1 - 1))
    have hf (y : ℝ) (hy : 0 < y) : HasDerivAt f (D y) y :=
      hasDerivAt_ofReal_cpow_const hy.ne' (neg_ne_zero.mpr hs₀)
    have hD (y : ℝ) (hy : 0 < y) : HasDerivAt D (A y) y :=
      (hasDerivAt_ofReal_cpow_const hy.ne' hs₁).const_mul (-s)
    have hA (y : ℝ) (hy : a ≤ y) :
        ‖A y‖ ≤ ‖s‖ * ‖s + 1‖ * ((j : ℝ) + 1) ^ (-σ - 2) := by
      have hy₁ : 1 ≤ y := by linarith
      have hn : ‖-s - 1‖ = ‖s + 1‖ := by
        rw [show -s - 1 = -(s + 1) by ring, norm_neg]
      have hr : (-s - 1 - 1).re = -s.re - 2 := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
        ring
      calc
        ‖A y‖ = ‖s‖ * ‖s + 1‖ * y ^ (-s.re - 2) := by
          simp only [A, norm_mul, norm_neg, hn, mul_assoc, hr,
            Complex.norm_cpow_eq_rpow_re_of_pos (ha₀.trans_le hy)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          exact (Real.rpow_le_rpow_of_exponent_le hy₁ (show -s.re - 2 ≤ -σ - 2 by
            linarith)).trans (Real.rpow_le_rpow_of_nonpos (by linarith) (ha.trans hy)
              (by linarith))
    have step {u v : ℝ → ℂ} {x M : ℝ}
        (hd : ∀ y ∈ Icc x (x + 1), HasDerivAt u (v y) y)
        (hb : ∀ y ∈ Icc x (x + 1), ‖v y‖ ≤ M) :
        ‖u (x + 1) - u x‖ ≤ M := by
      have h₀ : x ∈ Icc x (x + 1) := ⟨le_rfl, by linarith⟩
      have h₁ : x + 1 ∈ Icc x (x + 1) := ⟨by linarith, le_rfl⟩
      have hh : ‖u (x + 1) - u x‖ ≤ M * ‖(x + 1) - x‖ := by
        first
        | exact (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun y hy => (hd y hy).hasDerivWithinAt) hb h₀ h₁
        | exact (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun y hy => (hd y hy).hasDerivWithinAt) hb h₁ h₀
      simpa only [show x + 1 - x = 1 by ring, norm_one, mul_one] using hh
    let G := fun y : ℝ => f (y + 1) - f y
    have hG (y : ℝ) (hy : y ∈ Icc a (a + 1)) :
        HasDerivAt G (D (y + 1) - D y) y := by
      have hp : 0 < y := ha₀.trans_le hy.1
      have hp' : 0 < y + 1 := by linarith
      have ht : HasDerivAt (fun z : ℝ => z + 1) 1 y := (hasDerivAt_id y).add_const 1
      have H := hf (y + 1) hp'
      have hd : HasDerivAt (fun z : ℝ => f (z + 1)) (D (y + 1)) y := by
        first
        | simpa [Function.comp_def] using H.scomp y ht
        | simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
            H.hasFDerivAt.comp_hasDerivAt y ht
        | simpa using H.comp_add_const 1
      exact hd.sub (hf y hp)
    change ‖f a - 2 * f (a + 1) + f (a + 2)‖ ≤ _
    rw [show f a - 2 * f (a + 1) + f (a + 2) = G (a + 1) - G a by
      dsimp only [G]; rw [show a + 1 + 1 = a + 2 by ring]; ring]
    refine step hG (fun y hy => ?_)
    exact step (u := D) (v := A) (x := y)
      (fun z hz => hD z (ha₀.trans_le (hy.1.trans hz.1)))
      (fun z hz => hA z (hy.1.trans hz.1))

end EtaCrossings
```
