```lean
theorem cpow_neg_binomial_dyadic_budget {s : ℂ} (H K : ℕ) (hH : ‖s‖ ≤ H)
    {a : ℝ} (ha : 1 ≤ a) (ha₂ : a ≤ 2) :
    let c : ℕ → ℂ := Nat.rec (motive := fun _ => ℂ) 1
      (fun k v => ((k : ℂ) - s) * v / ((k : ℂ) + 1))
    a * ‖(s - (K : ℂ)) * c K‖ * (1 - 1 / a) ^ (K + 1) ≤
      ‖s‖ * 3 ^ H * (3 / 4) ^ K := by
  intro c
  have comb (n j : ℕ) :
      ((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ) =
        ((n : ℝ) + 1) * (n.choose j : ℝ) := by
    induction n generalizing j with
    | zero => cases j <;> simp [Nat.choose]
    | succ n ih =>
      cases j with
      | zero => simp
      | succ j =>
        have h₁ := ih j
        have h₂ := ih (j + 1)
        have hA : ((n + 1).choose (j + 1) : ℝ) =
            (n.choose j : ℝ) + (n.choose (j + 1) : ℝ) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        have hB : ((n + 1 + 1).choose (j + 1 + 1) : ℝ) =
            ((n + 1).choose (j + 1) : ℝ) + ((n + 1).choose (j + 1 + 1) : ℝ) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        simp only [Nat.cast_succ] at h₂ ⊢
        rw [hB]
        linear_combination h₁ + h₂ - ((n : ℝ) + 1) * hA
  have envelope (h k : ℕ) :
      ((h + k).choose k : ℝ) ≤ (3 : ℝ) ^ h * (3 / 2 : ℝ) ^ k := by
    induction h generalizing k with
    | zero =>
      simpa using (show (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k from one_le_pow₀ (by norm_num))
    | succ h ih =>
      induction k with
      | zero =>
        simpa using (show (1 : ℝ) ≤ (3 : ℝ) ^ (h + 1) from one_le_pow₀ (by norm_num))
      | succ k ik =>
        have hp : ((h + 1 + (k + 1)).choose (k + 1) : ℝ) =
            ((h + 1 + k).choose k : ℝ) + ((h + (k + 1)).choose (k + 1) : ℝ) := by
          rw [show h + (k + 1) = h + 1 + k by omega]
          change (((h + 1 + k) + 1).choose (k + 1) : ℝ) = _
          rw [Nat.choose_succ_succ, Nat.cast_add]
        calc
          _ = _ := hp
          _ ≤ (3 : ℝ) ^ (h + 1) * (3 / 2 : ℝ) ^ k +
              3 ^ h * (3 / 2 : ℝ) ^ (k + 1) := add_le_add ik (ih (k + 1))
          _ = _ := by simp only [pow_succ]; ring
  let d (k : ℕ) := (s - (k : ℂ)) * c k
  have major (k : ℕ) : ‖d k‖ ≤ ‖s‖ * ((H + k).choose k : ℝ) := by
    induction k with
    | zero =>
      have hc : c 0 = 1 := rfl
      simp [d, hc]
    | succ k ih =>
      have hc : c (k + 1) = -(d k) / ((k : ℂ) + 1) := by
        change ((k : ℂ) - s) * c k / ((k : ℂ) + 1) =
          -((s - (k : ℂ)) * c k) / ((k : ℂ) + 1)
        ring
      have hn : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        simpa only [Nat.cast_succ] using Complex.norm_natCast (k + 1)
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have step : ((k : ℝ) + 1) * ‖d (k + 1)‖ =
          ‖s - ((k + 1 : ℕ) : ℂ)‖ * ‖d k‖ := by
        change _ * ‖(s - ((k + 1 : ℕ) : ℂ)) * c (k + 1)‖ = _
        rw [hc, norm_mul, norm_div, norm_neg, hn]
        field_simp [hk.ne'] <;> ring
      have hfac : ‖s - ((k + 1 : ℕ) : ℂ)‖ ≤ (H : ℝ) + (k : ℝ) + 1 := calc
        _ ≤ ‖s‖ + ‖((k + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [Complex.norm_natCast, Nat.cast_succ]; linarith
      have hC := comb (H + k) k
      rw [Nat.cast_add] at hC
      have bound : ((k : ℝ) + 1) * ‖d (k + 1)‖ ≤
          ((k : ℝ) + 1) * (‖s‖ * ((H + (k + 1)).choose (k + 1) : ℝ)) := calc
        _ = _ := step
        _ ≤ ((H : ℝ) + (k : ℝ) + 1) * (‖s‖ * ((H + k).choose k : ℝ)) :=
          mul_le_mul hfac ih (norm_nonneg _) (by positivity)
        _ = _ := by linear_combination -‖s‖ * hC
      exact le_of_not_gt (fun h => (not_lt_of_ge bound) (mul_lt_mul_of_pos_left h hk))
  have ha₀ : 0 < a := by linarith
  have ht₀ : 0 ≤ 1 - 1 / a := sub_nonneg.mpr ((div_le_iff₀ ha₀).mpr (by simpa using ha))
  have ht : 1 - 1 / a ≤ 1 / 2 := by
    have h := (le_div_iff₀ ha₀).mpr (show (1 / 2 : ℝ) * a ≤ 1 by linarith)
    linarith
  have hd : ‖d K‖ ≤ ‖s‖ * ((3 : ℝ) ^ H * (3 / 2 : ℝ) ^ K) :=
    (major K).trans (mul_le_mul_of_nonneg_left (envelope H K) (norm_nonneg s))
  change a * ‖d K‖ * (1 - 1 / a) ^ (K + 1) ≤ _
  calc
    _ ≤ (2 * (‖s‖ * ((3 : ℝ) ^ H * (3 / 2 : ℝ) ^ K))) * (1 / 2 : ℝ) ^ (K + 1) :=
      mul_le_mul (mul_le_mul ha₂ hd (norm_nonneg _) (by norm_num))
        (pow_le_pow_left₀ ht₀ ht _) (pow_nonneg ht₀ _) (by positivity)
    _ = ‖s‖ * 3 ^ H * ((3 / 2 : ℝ) * (1 / 2)) ^ K := by
      rw [pow_succ (1 / 2 : ℝ) K, mul_pow]
      ring
    _ = _ := by norm_num
```
