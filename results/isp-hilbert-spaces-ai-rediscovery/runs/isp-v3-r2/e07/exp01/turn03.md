```lean
open scoped BigOperators

theorem compression_cut_leakage_le
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T P₀ Q : H →L[ℂ] H)
    (hpq : P₀ * Q = Q) (hqp : Q * P₀ = Q) (hcontract : ‖Q‖ ≤ 1)
    (hcut : Q * (P₀ * T * Q) = P₀ * T * Q) :
    ‖(1 - Q) * T * Q‖ ≤ ‖(1 - P₀) * T * P₀‖ := by
  have he : Q * T * Q = P₀ * T * Q := by
    simpa only [← mul_assoc, hqp] using hcut
  have hid : (1 - Q) * T * Q = ((1 - P₀) * T * P₀) * Q := by
    calc
      _ = T * Q - Q * T * Q := by noncomm_ring
      _ = T * Q - P₀ * T * Q := by rw [he]
      _ = (1 - P₀) * T * Q := by noncomm_ring
      _ = ((1 - P₀) * T * P₀) * Q := by simp only [mul_assoc, hpq]
  calc
    ‖(1 - Q) * T * Q‖ = ‖((1 - P₀) * T * P₀) * Q‖ := congrArg norm hid
    _ ≤ ‖(1 - P₀) * T * P₀‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ ‖(1 - P₀) * T * P₀‖ := mul_le_of_le_one_right (norm_nonneg _) hcontract

-- Embed an old vector as L identical blocks scaled by 1 / √L.
-- D is its squared distance to a Jordan tail cut starting in block q.
theorem repeated_block_tail_extension_lower_bound {d L : ℕ}
    (q : Fin L) (r : ℕ) (x h : Fin d → ℂ)
    (hx : (∑ i, ‖x i‖ ^ 2) = 1) (hh : (∑ i, ‖h i‖ ^ 2) = 1) :
    let D (v : Fin d → ℂ) : ℝ :=
      (∑ b : Fin L, ∑ i : Fin d,
        if b < q ∨ (b = q ∧ (i : ℕ) < r) then ‖v i‖ ^ 2 else 0) / (L : ℝ)
    D h - (L : ℝ)⁻¹ ≤ D x := by
  classical
  let row (v : Fin d → ℂ) (b : Fin L) : ℝ :=
    ∑ i : Fin d, if b < q ∨ (b = q ∧ (i : ℕ) < r) then ‖v i‖ ^ 2 else 0
  have hb (b : Fin L) :
      row h b ≤ row x b + (if b = q then (1 : ℝ) else 0) := by
    by_cases hlt : b < q
    · simp [row, hlt, ne_of_lt hlt, hh, hx]
    · by_cases he : b = q
      · subst b
        have hu : row h q ≤ 1 := by
          rw [← hh]
          unfold row
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _
        have hl : 0 ≤ row x q := by
          unfold row
          apply Finset.sum_nonneg
          intro i _
          split_ifs <;> positivity
        rw [if_pos rfl]
        linarith
      · simp [row, hlt, he]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
  rw [Finset.sum_add_distrib] at hs
  have hone : (∑ b : Fin L, if b = q then (1 : ℝ) else 0) = 1 := by simp
  rw [hone] at hs
  change (∑ b, row h b) / (L : ℝ) - (L : ℝ)⁻¹ ≤ (∑ b, row x b) / (L : ℝ)
  rw [sub_le_iff_le_add]
  simpa only [add_div, one_div] using
    div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) L)
```
