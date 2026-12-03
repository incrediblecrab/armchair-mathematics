```lean
private theorem chainN_strict_bound {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : v * a ^ 85 = 53760 * (5 : ℝ) ^ 80) :
    86 * b ^ 84 / a ^ 85 < v / (5 / b) ^ 84 := by
  apply (lt_div_iff₀ (pow_pos (div_pos (by norm_num : (0 : ℝ) < 5) hb) 84)).2
  rw [div_pow]
  calc
    (86 * b ^ 84 / a ^ 85) * (5 ^ 84 / b ^ 84) = 86 * 5 ^ 84 / a ^ 85 := by
      field_simp [ha.ne', hb.ne'] <;> ring
    _ < v := (div_lt_iff₀ (pow_pos ha 85)).2 (by rw [hv]; norm_num)

theorem notP_of_chainN_volumes {K : Set (E 85)} (hK : IsConvexBody K)
    (hvol : bodyVolume K = 5 / (Nat.factorial 85 : ℝ))
    (hproj : bodyVolume (projectionBody K) * (Nat.factorial 84 : ℝ) ^ 85 =
      53760 * (5 : ℝ) ^ 80)
    (hs : ratio (simplex 85) =
      ((85 : ℝ) + 1) * (Nat.factorial 85 : ℝ) ^ (85 - 1) /
        ((85 - 1).factorial : ℝ) ^ 85) :
    ¬ P := by
  intro hp
  have h := hp 85 (by decide) K hK
  rw [hs] at h
  change bodyVolume (projectionBody K) / bodyVolume K ^ 84 ≤
    ((85 : ℝ) + 1) * (Nat.factorial 85 : ℝ) ^ 84 / (Nat.factorial 84 : ℝ) ^ 85 at h
  rw [hvol, show (85 : ℝ) + 1 = 86 by norm_num] at h
  have ha : (0 : ℝ) < Nat.factorial 84 := by exact_mod_cast Nat.factorial_pos 84
  have hb : (0 : ℝ) < Nat.factorial 85 := by exact_mod_cast Nat.factorial_pos 85
  exact (not_lt_of_ge h) (chainN_strict_bound ha hb hproj)
```
